import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 20341569134595))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37933755179011) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 18143619719177) (leaf 44535120011273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227337) (leaf 4342025)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342031) (leaf 4374799)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 18143082831881)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4342037) (leaf 30238247673863)))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4276503) (leaf 4342039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84114317434889) (leaf 84118612418583)) (.fork (leaf 84118612418581) (.fork (leaf 84116465000473) (leaf 84118612484121)))) (.fork (.fork (leaf 84116464934921) (.fork (leaf 693273020434023940974270644232) (leaf 4276505))) (.fork (leaf 4342041) (.fork (leaf 85214231765019) (leaf 85214097530891))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 44, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342045) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915343) (leaf 53328528793625)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (leaf 53328528744465) (.fork (leaf 54428308889603) (leaf 54428443107331))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 32438747504683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4374827) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4243757) (.fork (leaf 4374829) (leaf 61026049810447))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4374831))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 98410250559539) (leaf 98414008655923)) (.fork (leaf 31339772813363) (.fork (leaf 99513654485043) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (leaf 4358453) (.fork (leaf 31339772796951) (leaf 100609139597335))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 11, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100613300346919) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4325687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358455) (leaf 66524279136309)) (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 772530197463219540782976663576)))) (.fork (.fork (leaf 4276537) (.fork (leaf 4358457) (leaf 4374841))) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924883483))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33539064504365) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 782434928916963015502575599644) (leaf 4374845)))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26, 14, 62, 94] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 4211007)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 55530236715013))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 15, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4243781) (leaf 4309317))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 807196750615330164414538596358))) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4391239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4391241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243))) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4391245) (.fork (leaf 61029271330891) (leaf 52232104534031))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4211027) (.fork (leaf 64327672045651) (leaf 117104230178899))) (.fork (leaf 64327672045637) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))) (.fork (leaf 4342103) (.fork (leaf 53332287348821) (leaf 66526426882133))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 53332555817045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 861672762837914890463374573596) (leaf 4243805))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800609) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 124802288148579))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (leaf 64328209031237) (.fork (leaf 61029942616163) (leaf 65428391780451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029808365639) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 66528037642341))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415221)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 69826975031351) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66528440295481))) (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 70927023824959)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227999) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4358527)))) (.fork (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (leaf 74225961426947) (leaf 80823031193603)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (.fork (leaf 90718904295555) (leaf 90719709601923))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)))) (.fork (.fork (leaf 119311441272983) (.fork (leaf 4522391) (leaf 88520954929301))) (.fork (leaf 88520954929289) (.fork (leaf 88520954929177) (leaf 84122774085657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101715094462489) (leaf 88520954912793)) (.fork (leaf 119307817394313) (.fork (leaf 88520954814489) (leaf 119307817394201)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))) (.fork (leaf 87421577486363) (.fork (leaf 102814740275227) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 121506572230805)))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 105014032031895))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (.fork (leaf 97318390292525) (leaf 95119232770093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4571565) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (leaf 106114751766697) (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974323) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 105015642841143)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 101717107875993) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 136902151184553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 141300197744829)) (.fork (leaf 141300197744801) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007486173319))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 122609976598727) (leaf 4587975)))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 128107668906183) (leaf 119311039013061))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128107668906181) (leaf 128107668971721)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4489675) (leaf 112713566560397))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 114912858317001) (.fork (leaf 1148880900271092483464258256976) (leaf 4506065))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587985) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 117112149942421))) (.fork (leaf 117111210025045) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)))) (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4587989))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455))) (.fork (leaf 4587991) (.fork (leaf 119311441764553) (leaf 136903762043093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 121510733455565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 4587999) (leaf 4563499))) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108608643239) (leaf 127008828350631))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 136904835670185))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4473321)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (leaf 139104127393965) (.fork (leaf 1223161534459014884902751813742) (leaf 4407791))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 139104664576213) (.fork (leaf 139104933028069) (leaf 139104933028053))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1242968575382764907675556167798)) (.fork (leaf 4588023) (.fork (leaf 136905775554793) (leaf 136905641238745)))) (.fork (.fork (leaf 4497955) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4432411))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 1267728283084220674327277469824))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424193) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1597507))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1826911) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (leaf 98416558759961)) (.fork (leaf 99516070404121) (.fork (leaf 98418035154991) (leaf 99517546799151)))) (.fork (.fork (leaf 100617058443311) (.fork (leaf 138000454344751) (leaf 99517815234611))) (.fork (leaf 100617461096501) (.fork (leaf 117110135758901) (leaf 138000856997941))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 1204235) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 548875) (leaf 1597451))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 16912449547))))) :=
  ⟨⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912572540) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13691412556))))) :=
  ⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 548899) (leaf 1597475))))) :=
  ⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))))) :=
  ⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) :=
  ⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 138550545711156))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) :=
  ⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 138550679928886)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) :=
  ⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 138551887888456))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (leaf 138552693194836) (.fork (leaf 138552827412566) (leaf 2236427))))) :=
  ⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2547723) (.fork (leaf 2727947) (leaf 2744331)))) (.fork (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859))) (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3088523))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 26 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350667) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891)))) (.fork (.fork (leaf 3579915) (.fork (leaf 3580043) (leaf 3678219))) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) :=
  ⟨⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 3842187) (.fork (leaf 2482323) (leaf 2695315)))) (.fork (.fork (leaf 2728083) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 41 1 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3743891) (.fork (leaf 3776659) (leaf 3793043))) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4169875))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 1 (by decide)),⟨(endpointC h 8 1 37 1 (by decide)),(endpointC h 8 1 38 1 (by decide))⟩⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2547747) (.fork (leaf 2695203) (leaf 2727971))) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3022883))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 26 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 1 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3350563) (leaf 3350691)))) (.fork (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530787))) (.fork (leaf 3530915) (.fork (leaf 3579939) (leaf 3580067))))) :=
  ⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 0 11 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 22 1 (by decide))⟩⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 0 25 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743779) (.fork (leaf 3743907) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (leaf 3792931)) (.fork (leaf 3842211) (.fork (leaf 18322145326) (leaf 20738064430))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 35 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 38 1 (by decide))⟩,⟨(endpointC h 16 1 41 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 27448950830)))) (.fork (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30133305390))) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 31072829486))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨(endpointC h 22 0 35 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 20872331316) (.fork (leaf 22348726324) (leaf 22482944052)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25704169524) (leaf 27448999988))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 26 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522741812) (leaf 28791177268)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (.fork (leaf 31072878644) (leaf 18322210870))) (.fork (leaf 20335476790) (.fork (leaf 20738129974) (leaf 22348742710))))) :=
  ⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 21 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨(endpointC h 26 0 22 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22482960438) (leaf 23690919990)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 25704185910)))) (.fork (.fork (leaf 27449016374) (leaf 28522758198)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934))))) :=
  ⟨⟨⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2695235) (leaf 2728003))) (.fork (leaf 2744387) (.fork (leaf 2809923) (leaf 2891843))))) :=
  ⟨⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 38 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795))) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971))))) :=
  ⟨⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))) (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963))) (.fork (leaf 3842243) (.fork (leaf 18322358344) (leaf 20335624264))))) :=
  ⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 38 1 (by decide))⟩⟩,⟨(endpointC h 32 1 41 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))) (.fork (.fork (leaf 25704333384) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 28925558856))))) :=
  ⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 21 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31475695688) (leaf 34160050248)))) (.fork (.fork (leaf 18322391116) (.fork (leaf 20335657036) (leaf 20738310220))) (.fork (leaf 20872527948) (.fork (leaf 23691100236) (leaf 24764842060))))) :=
  ⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),⟨(endpointC h 35 0 41 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩,⟨(endpointC h 37 0 26 0 (by decide)),⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301712972) (leaf 25704366156)) (.fork (leaf 27449196620) (.fork (leaf 28522938444) (leaf 28925591628)))) (.fork (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (leaf 30670422092) (.fork (leaf 31475728460) (leaf 31609946188))))) :=
  ⟨⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨(endpointC h 37 0 35 1 (by decide)),⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 20872544334) (.fork (leaf 22348939342) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 27449213006))) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 26 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (.fork (leaf 31475744846) (leaf 18322456660)))) (.fork (.fork (leaf 20335722580) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25704431700) (leaf 27449262164))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 41 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 62 0 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 30938923092)))) (.fork (.fork (leaf 31073140820) (.fork (leaf 18322473046) (leaf 23691182166))) (.fork (leaf 24764923990) (.fork (leaf 25301794902) (leaf 25570230358))))) :=
  ⟨⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 38 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449278550) (leaf 28523020374)) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478)))) (.fork (.fork (leaf 18322784380) (.fork (leaf 20201832572) (leaf 20336050300))) (.fork (leaf 20872921212) (.fork (leaf 22349316220) (leaf 23691493500))))) :=
  ⟨⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨(endpointC h 61 0 26 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31610339452))))) :=
  ⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 18143619719177) (leaf 44535120011273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4342025)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))))) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 4374799)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 18143082831881)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4342037) (leaf 30238247673863)))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733882083300511727622)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4276503) (leaf 4342039))))) (.fork (.fork (.fork (leaf 84114317434889) (leaf 84118612418583)) (.fork (leaf 84118612418581) (.fork (leaf 84116465000473) (leaf 84118612484121)))) (.fork (.fork (leaf 84116464934921) (.fork (leaf 693273020434023940974270644232) (leaf 4276505))) (.fork (leaf 4342041) (.fork (leaf 85214231765019) (leaf 85214097530891)))))) (.fork (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4342045) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915343) (leaf 53328528793625)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (leaf 53328528744465) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4374823) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4374827) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4243757) (.fork (leaf 4374829) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4374831))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 98410250559539) (leaf 98414008655923)) (.fork (leaf 31339772813363) (.fork (leaf 99513654485043) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (leaf 4358453) (.fork (leaf 31339772796951) (leaf 100609139597335)))))) (.fork (.fork (.fork (.fork (leaf 100613300346919) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4325687))))) (.fork (.fork (.fork (leaf 4358455) (leaf 66524279136309)) (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 772530197463219540782976663576)))) (.fork (.fork (leaf 4276537) (.fork (leaf 4358457) (leaf 4374841))) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 782434928916963015502575599644) (leaf 4374845)))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 4211007)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4243781) (leaf 4309317))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 807196750615330164414538596358))) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4391239)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243))) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)))))) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4391245) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4211027) (.fork (leaf 64327672045651) (leaf 117104230178899))) (.fork (leaf 64327672045637) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))) (.fork (leaf 4342103) (.fork (leaf 53332287348821) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 861672762837914890463374573596) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800609) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 124802288148579))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (leaf 64328209031237) (.fork (leaf 61029942616163) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415221)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 69826975031351) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66528440295481))) (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 70927023824959)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227999) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4358527)))) (.fork (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (leaf 74225961426947) (leaf 80823031193603)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (.fork (leaf 90718904295555) (leaf 90719709601923))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)))) (.fork (.fork (leaf 119311441272983) (.fork (leaf 4522391) (leaf 88520954929301))) (.fork (leaf 88520954929289) (.fork (leaf 88520954929177) (leaf 84122774085657)))))) (.fork (.fork (.fork (.fork (leaf 101715094462489) (leaf 88520954912793)) (.fork (leaf 119307817394313) (.fork (leaf 88520954814489) (leaf 119307817394201)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))) (.fork (leaf 87421577486363) (.fork (leaf 102814740275227) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 121506572230805)))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4571565) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (leaf 106114751766697) (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 105015642841143)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 101717107875993) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 141300197744829)) (.fork (leaf 141300197744801) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860))))) (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007486173319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 122609976598727) (leaf 4587975)))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 128107668906183) (leaf 119311039013061))))) (.fork (.fork (.fork (leaf 128107668906181) (leaf 128107668971721)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4489675) (leaf 112713566560397))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 114912858317001) (.fork (leaf 1148880900271092483464258256976) (leaf 4506065))))) (.fork (.fork (.fork (leaf 4587985) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 117112149942421))) (.fork (leaf 117111210025045) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))))) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)))) (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4587989))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455))) (.fork (leaf 4587991) (.fork (leaf 119311441764553) (leaf 136903762043093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 4587999) (leaf 4563499))) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108608643239) (leaf 127008828350631))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4473321)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (leaf 139104127393965) (.fork (leaf 1223161534459014884902751813742) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 139104664576213) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1242968575382764907675556167798)) (.fork (leaf 4588023) (.fork (leaf 136905775554793) (leaf 136905641238745)))) (.fork (.fork (leaf 4497955) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4432411))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1597507))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2105473) (leaf 98416558759961)) (.fork (leaf 99516070404121) (.fork (leaf 98418035154991) (leaf 99517546799151)))) (.fork (.fork (leaf 100617058443311) (.fork (leaf 138000454344751) (leaf 99517815234611))) (.fork (leaf 100617461096501) (.fork (leaf 117110135758901) (leaf 138000856997941)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 1204235) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 548899) (leaf 1597475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 138550545711156))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 138550679928886)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (leaf 138552693194836) (.fork (leaf 138552827412566) (leaf 2236427)))))) (.fork (.fork (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2547723) (.fork (leaf 2727947) (leaf 2744331)))) (.fork (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859))) (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3088523))))) (.fork (.fork (.fork (leaf 3350667) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891)))) (.fork (.fork (leaf 3579915) (.fork (leaf 3580043) (leaf 3678219))) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 3842187) (.fork (leaf 2482323) (leaf 2695315)))) (.fork (.fork (leaf 2728083) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3743891) (.fork (leaf 3776659) (leaf 3793043))) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4169875)))))) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2547747) (.fork (leaf 2695203) (leaf 2727971))) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3350563) (leaf 3350691)))) (.fork (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530787))) (.fork (leaf 3530915) (.fork (leaf 3579939) (leaf 3580067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743779) (.fork (leaf 3743907) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (leaf 3792931)) (.fork (leaf 3842211) (.fork (leaf 18322145326) (leaf 20738064430))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 27448950830)))) (.fork (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30133305390))) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 31072829486)))))) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 20872331316) (.fork (leaf 22348726324) (leaf 22482944052)))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 25704169524) (leaf 27448999988))))) (.fork (.fork (.fork (leaf 28522741812) (leaf 28791177268)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (.fork (leaf 31072878644) (leaf 18322210870))) (.fork (leaf 20335476790) (.fork (leaf 20738129974) (leaf 22348742710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22482960438) (leaf 23690919990)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 25704185910)))) (.fork (.fork (leaf 27449016374) (leaf 28522758198)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2695235) (leaf 2728003))) (.fork (leaf 2744387) (.fork (leaf 2809923) (leaf 2891843)))))) (.fork (.fork (.fork (.fork (leaf 2891971) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795))) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))) (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963))) (.fork (leaf 3842243) (.fork (leaf 18322358344) (leaf 20335624264)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))) (.fork (.fork (leaf 25704333384) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31475695688) (leaf 34160050248)))) (.fork (.fork (leaf 18322391116) (.fork (leaf 20335657036) (leaf 20738310220))) (.fork (leaf 20872527948) (.fork (leaf 23691100236) (leaf 24764842060)))))) (.fork (.fork (.fork (.fork (leaf 25301712972) (leaf 25704366156)) (.fork (leaf 27449196620) (.fork (leaf 28522938444) (leaf 28925591628)))) (.fork (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (leaf 30670422092) (.fork (leaf 31475728460) (leaf 31609946188))))) (.fork (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 20872544334) (.fork (leaf 22348939342) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 27449213006))) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (.fork (leaf 31475744846) (leaf 18322456660)))) (.fork (.fork (leaf 20335722580) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25704431700) (leaf 27449262164))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 30938923092)))) (.fork (.fork (leaf 31073140820) (.fork (leaf 18322473046) (leaf 23691182166))) (.fork (leaf 24764923990) (.fork (leaf 25301794902) (leaf 25570230358)))))) (.fork (.fork (.fork (.fork (leaf 27449278550) (leaf 28523020374)) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478)))) (.fork (.fork (leaf 18322784380) (.fork (leaf 20201832572) (leaf 20336050300))) (.fork (leaf 20872921212) (.fork (leaf 22349316220) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31610339452))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [30403909419284944162817,31584645172782617628675,43893531317140859200334999466348549,513829190448619188720341000,29856974738307892275596510602104842,67236480008625425255110598558005854947207091490837,29856945013238511299420266272559155,170826000649884076161722269654402371651,6106159710532670938740824120953517701302193198902977007692,2436488464164506157716462047343,2416720113589386319141960028274,244597423605448176702958263867608043636,249914984625695158228834904699001540733,14929497640064998188493960675823756,28383391819380094958027338019104601112901090350382878318794720751539097769,26611551472501694385986224773140677,38133366582021425159386365506031846,200727545010089187232405967261389066473,200727545178449032575217684647669960938,1911588589766211018007340781840,305741587804228498985678562294759821585,1050918905173635235550242280267536661909782,204715715923834479875035254791665914137,745384844551846867493296170711402332502250968880517412,252573765106094788093570493781053444390,244597424061034291742784208821217038631,180786690887054981592196098807461843240,2795589178279578608743152335584827031729545696354209435951,42512821916204311943080085215842608,180786690887057399296261342489443832119,252573765106100831984798803976665862458,20203458987565664189559851069346113,2466242550864079988654623822151,1980881787940040924049445228873,3019831643854614188806996419981167203565168977868610558834815806247247,3763488851832612090560235606353,3397316979357704972873377524882549421348521220936544542783184104231277,2341300876828104719811335405163223560130926,19180040270022906191279623248289334568771031408,44999562130569934457289598760170014600711503915236869909516680,180786690887057399296261375476134842762,4536095224758256227553485590923,32886730854116157514563312765433374896712696566159,249914984625687904231195323970551976340,25151990491887668129870123727786390,30830520495764038638417111588180375,24738770898754566625795793338760459640499477917918521794450403224369795484,3019831643854614188806996419948497437397910237550232728940133715841438,9991871886776692911944006947059867762971120048,1897340249302503425089619061573704943455134021022966015682481407899146395811615159,1050914916353832944209122186336155575030206,742373053580601226214619294207219453011845426558964165,20528264761449158454122476777116107,1408684777854132067179386852519261682012022848258189995317239965212205871825124266903171579888522165125867969610073414126770275324409,3142467069152843407176122764498828357899501309298305089694907204201108254343041535]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 69238073312410916417394939113445813425418618170178274921054735040960932988955693594043666316851376466996447414780764783333927366972411939899780326708757954977736408368913181684808531025250837218111752582071377850641909125209901042460477460649732775851090331934632700212914905153836337489077608437021757562034215663913458127166148628262570231138409441338634490845103455712533384182296992971226168704404373205599781095848044757796179114884599847736275040013028834107812915318207457852092200623435939439242458358939647721997212753397789114521108245437116188692939988509677700163819312032104051289713416401193443045898519540570174635979974446509924820522809220233205574782783895995474301719146884060956229782860566305537021124362013834619193153581609190652222902150386361157306303888766098877517134844464170974260431282641390788224176217749226599943935682587514809766902972011219469338123788730997779693298752392737547312072707821550467680001186159027612332629495902371111169749676346015017214384766589358245772399955018763320976102762415096337133797151089942098276072013338087412782608405664093699934889840069764434340536408469606078086379415926259686499791204733974282214586808297101718495160226559724585387167075292298012472554390852819381423529174296209597411365009031610690624835647317442708310405726675693967496179591089404394474436225859828508350701117219514757357667428500172705026168972290164999092034836048411914691977844001694779406738334132513364106168189127118620674741785940111930648574968713065630698471351720883853433715347993340223682925329334869878018198779643591640479351312878977273674169857145564463373214752184586350435646366618479627088091911839397385165351169442698861807037622798435197438268513995678307766629839776503284129739354717624896372266650336494685353841784095366892187397323754247080553039256878996581288582911155904959578893733766291389617809960646801892049053729620723968718804214597211444562584808840892889164750300595339884432079078611844712603151234212848665414832048298727358522226460605593361955999913108292159498614963989471497833840927373441622722857303712185470259645387766085776367958756319223580242204456551694639537827249391928211990028722834003487865493774408058921945896529125890460726845151542747442382421845060589811684044371704212729631870720811511811226199547911077223455478109321503866958624454068231119989576712657613088088371860951157147788671116660669991246171384243240329449234212089276669539603178594819823352167316409974401431603669917782790148774150412028120608483577233195164935663617223554808262927302735328192356122044661673936275245389005886073437405054563125164454266451062040954656204563313832905492882613898799871738679388273908647175622726207152200903393787473095366514705885940683406569921034494741967839239422414510347135364206508645659453998273979557962671777967099539008296468626821245322128240462793614452401889102177329943352279078122348482578950896088839541564761020091433521431952180439941422)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [244597423605431251298329449129104020190,233962301564954213651349218352329397042,126333884515710036545094302874017239320248304704657865471126305549522535455919824187790317,140400628718,22068687851214777970012097658524658,2308629783299049774904388932634775343338485,233962301564917945434038904101108487159,204715716399240931661029344854877541369,141474763770,43567269502090665129625028923593724,244597423595527730689204753130610758654,180786691055414826934773596026428462079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 25002449087574893709932592780779803237657162335600681797986431675718519694488718568765032822683355029041810732354549506397562386004649753612466112015099075151755714204706973886942577190166776080464099998068425066444888391636069873967900041146172296958903464178040798771437798696933636488082508625858420510549735531703236879328738228165817659269993728112577519317820973679887704552959789584222812501093001099901699017988455633210106362219675168906767225263335465491520599912793220943056769652645919600542775309223507185583055081817356598714733136192369788059023602264110652061148608454213200208644055595516977617008461846625843082353624349406000908349303731119389333080695506788126730713690632442673056576561243459003934163313902112049885976609326518003863675864243655821568325702519111739255248160461273332964445734955194415149376426440556424849850983623119324813418608437749062379248585522749783402190115526082286296719885762500700440101355524884647164243095720471169441125932055856852683661719461624424478746960467568696545527808889695963659480453309897612331418597647399888002799146188937107321724709235789783815228201355888220206474172892887012514931224383500981196782098096898670058972688272512515446878875045558003849210363310356852551831391446369342080723728269602545771053539666920245330355699465365456162676696611705630256644350778549551327557283411951772401839050878999285713910447747799494809797318122509913248013448785245342984265425172199925913151944807503578261836361127587387151731316278304898559837457413041240386281112469493727488255255204140962761942549695119828946583954151250212281711121007745934480185593017047137022285601063990444279356851852601099354335360262864527115966626321311266173647422616980690141679993056500145574412149139998246067982306180647046479046146980075623887741668543762523648385586018426263426253655679197081484185501370347204323267614383868173187009840012487083138307073888126467768510663315260535825290170989226378227266001456965913409122592763331923644073485707024889406146947305290929121024825146680622449871088670376063751173404741088195513761524442649039142467548002955151941235157761542622713338369102475851825909747806021624528065235777694539971197506553739720612383713728425393947944819432159206050924191658082137760961563469999655983918394009615081058307312033760417808152519890892360688951903520245938940935220700885383254737626903537107361505978785094003906605522051155800332020585056859659067716438289146460566129449657362611589058119859203801515633896114564587723635959193293006908989504721258374670607266103119587536008363956898558625434086741193627425395594560812205411441689082745768610488320271963362603519226652305451737088853752151560029273996151052095904587872874905299993545884329676290277782180007624082299056079104656617276904489924829124)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [180786691055414826935007800800579949569,180786691055417244786286724495748371459,233962301555033768375663631139632321541,281811994949073091083036218040371123206,34400878286054996355003299541554185,140940973068,101211739149,145237709838,143085245455,3644650234838908657026756776978,159524073467490538805740492614337565715,120540926997,281815159004971260743622292214492959767,3644650234838908665822849799192,271179793743935201530920368754601497629,24989711405599679413259709092336671,42269670743487100654289191162680356,29856974738307892383682901658997797,139865003049,149533529130,146311648302,281811264772426257750606996552715342896,142013273138,3644632100508856551023087981619,16227651028448488187694398508831797,1287211731688800043706501192404475069912759643485246519,74902377531,3288099320137791868688260273212,3288099321908733349556975440957,3723878398533872701730916635712,30506011848043778176203174583112770,2991094064391856910206391096388,3268289863133344097525284803653,26854801702185222375792807223039047,233962301564954213651349200758264304731,2206991148294064896001969964121238533673771585601999574111,34401264525765547754731697400452194,26936109646286007343011323707790435,2341300876828104719811334990829858818790500,43162096766047774152942870219265125,24989711368122979023220606944547943,751328401830199965595201289394025873053751355124290664,43242750948432238402841872903017581,180786690857339584946068513693184037998,253903155380969617994779996593158067312,271179793743935201531046476141237638262,30830530399284353119650688324736119,7798464254609042355747021680752402054281065045558397972403390997338197718649267260412846389251216178415768704,3723878398533908730527130326147,29856945013239396743135804331037830,22068687928586473165191941049422983,29856964834787577866453521574302857,297767842154862020708585894520412968075,171958012562145419995565990532705218262843770917331457696790782202433049583501019799113227984953767401779537543138167177831617679,2562374063762209117346495248766890654447785089369107994603785228816140356622129800691683334305092819663048437058706183316,2341300878207387803441047987334787848639640,2911758289621937579575088452761,233962301564954213651421275946368668827,29856945013238511299404873109771422,2221506200552036980309000792616955120719007,2562355592568517052431357862298920506274110959274220207458619543009626851204543184315290198096786904978177376860558693537,180786691213871151963536491380830639266,289791500822561956476607493682885170339,311059879228909325849004238567654429860,311059148824479106845913790120268010661,34887794776707811614253449079100585,42594189297145527381072347183256750,281815565128544398711162796566763541680,35374632025900666463176820036080818,4575714140242945341170752361654,244587769029903480873579303445681706171,29856974723800339286011030179058878,10220398790086987878816938745377439756583088250137807337792786018588685425893342588643046488159475744372790464,1426831177144611330219120544218050335418916197576470132342757444000829487311761687468018006187533150256957711766699074590243262110902878403138757,44542568424457712653901311507502282,200727545010123037155373195676716569803,206045106198739534249954757431967028429,2753282619418823563321563878606,41945152189828673927506035142104271,1408687486448392713068984534488275270017420607703464867861174155184069549211909501920326276875806407334394530533307524534653226685650,4555904682500627811459051951316,999813279286761791826310117152228161210990778504025303,22068856289649153511788581906420953,180789044280418483373714350468254405853,30506011848044368562085525836174558,34400779250852148744550678072136928,200727545010068633427437175704557556962,10073614878663623302073846208078106192372108090831037345873580332867922361823679560926565300760427700433294564,2911758290802529200292499756261,30506011848043777671793419247850726,26611551472501694331934218119288039,244591987771101040273507575079801099496,253903155380969617994779963607809234156,24502874109260193320881697697502446,249905249059177049409469909313231000816,20990847278756890445741485122774251973330471963892515527100983429146240194197639722407830330626633519229108809907715675624692,22392612138036380899976930207601909,1481023850745307100354381416260042962179320,1101580559825538042718301262144090851154053824177018107,26936099741556029352577140663915775,180786690877146625427060612515202602240,1644360053834124834132871930343372253205761,10000222922951941111480027592722658125410403520160417013331233000056803484041207649937859542260152991513416963,30506011848043778158188776342066439,206045106109543777467506061348937241865,34401264537855543892709526683784460,42837340469862738669863241236419858,43486615319706200879726026239841559,10055266889735702827758687294209908211989521079900455760300935132202089633067331285331539987534796007990727964,10128658845447385116130233562859574994095011159553840756260537975062471165102162799189780581234320029960475933,45110475893359959425771834543510815,45434994447018386152554990564087072,138791064865,138791327010,138792375587,138790016292,138790802725,138791589158,138791851303,138791982376,138792113449,138792244522,138793686316,41944676733798531495709248820712749,41944914447302065171209562179835182,139867362607,139865527600,139865724209,139865789746,139866051891,139866314036,139867100469,42269195287456958222492404841289014,145237447991,145239020856,145237841210,145237972283,145238758716,145238889789,145239807294,9926830967240258725330753670778772628161127931524267353954374647147159297754016533210084113361379656493798719,9926830967240258823108481324072991343304913440507032017371630157196421952006376136079618948560628969543669056,146310600002,146312435011,10000222922951941013702299939428439410266618011177652349913977490007540829788848047068324707060903678463546692,140937827653,140938876230,140939400519,42593713841115384949275560861865289,142011307338,142012290379,142013011276,142013207885,142014453070,42918232394773811676058716882441551,42918707850803954107855503203833168,143087670609,143085311314,143087342931,143086884180,143085049173,143084787030,143084983639,143085180248,143086753114,143086949723,143087015260,143087277405,143087539550,43242988661935772078342186262140255,144159774048,144158791009,144158725474,144159511907,144160101733,5318318563466990818758951769446,43568477840379120746757767385978215,147384472936,147385390441,147386439018,147384997227,147386045804,147384341871,147387094384,148458739057,148459787634,148459918707,148460049782,10147006834375305590445392476727772974477598170484422341833183175728303893858511074784805894459951722403042679,44867007691916920606535985130706296,149531956601,149533922682,150607009148,150605698429,150606615934,150606222719,10293790745798670167188485014027106538688578329791192333752388861449066957928174102501287081858999766342538625,42270086674409139736314939791775106,43243642335384419916664407853503875,8762595218031459531729811590747524,42269611266746657269405941041075589,43567685481380364176538565123380614,167492788613715547790515867301322298759,41946301012693421259463800241984904,42595338120010274713030112283137417,44217594224227918884573400583509386,44542112777886345611356556604085643,44866631331544772338139712624661900,45191149885203199064922868645238157,44136484395272087592125245222491534,43893095480028267547037878207059343,44542132587345121000604190248211856,44866651141003547727387346268788113,44461220852975272587126889360790930,43812342201985809133755960339600787,19148456740462739700920826275927444,45516064608692549449367529447626133,156864157657488472107364418473562871190,156865131292377609901809105535169205655,7413156484115140421938589542557653728425459787704506096425894046112389077047592656089398090932889087195059608,7449852461970981574272506703637237228880910396732780239830334950226946058836915935244295991830814131484726681,7963596156053952866974506504633497191006678985258901963108873742296747646389396075525292012176507123353621914,7963596156053952866974506504618675803584302512244684877027761690091529088352194083328241441423494242759710107,26936753373896771997326899487872412,37159692081219635016118158491751837,8550731801747411173959311313374473829693573490917473947149929618120880868411422672485344372219046390761887134,3644646608061341711345616721311,29857420399139886651724736125900192,3644646609242095408873055229345,3089975717721452691906410321314,2614616411533125862831633339811,30830500683885788332523516058834340,3723878398533908730527935632805,3723878398533872701730916668838,3723878398533908756916214699431,5070913132336882697309109884328,3723869935610413541557664486825,3763492480381300689683561190826,3723878398533908756920510715307,3644650234838872628229737813420,4417277155518394959670354580909,2674044787859293618926168249774,216680227991626147812073671582868936111,4516285764802221305012859180464,4516285765982939033117443495345,4516285765982939033116906624434,29856974740725743914825768683083187,3941811461496542637806823085492,3941850147122770305940413683125,3307908780684086572792720856502,216680227961899869652869847697550579127,216680227991626147811965585191812044216,3723878398533908756920509666745,3248480404358026903089242707386,3248480404358026903088705836475,2753243933792595895187973281212,216680227991626146631373964474400740797,3446574989898129970780940670398,3347527697054273456135469602239,5031297842006212819711761978816,4516285765982812925730270483905,4516285765982939033117445461442,4575694797429831507103957063107,4575714142308998702820923479492,4516266421989107470946063881669,215350837716757361801984392577199216070,3288099321908733349558586054087,4555885338949590164649665762760,4555904681762703998716461061577,4555904683533645479585176229322,215350837716757361802056450171237144011,4575714142308998702820921644492,4575714142308998702819847902669,4575714142308980677426222142926,4971874301531059630702224676303,4833217762395335503453115127248,280485769175771770241790212776003835345,4892646137836059539611007260114,4734189810446059357424277460435,4595523601084369933857033033172,3684259480983130226464554358229,3149396840492666722633322010070,3644650234838908665829293299159,3644650234838908665829292250584,3307908780684086572792722691545,4555904683533591429792578016730,4555904683533645479586786842075,4555904683533645479586788677084,3248480404358026903089244673501,3248480403177309174984658392542,4496476307207549781085215987167,4476666848432160529054062220768,28559851264043388645279596993844705,3723878398533854687332139701730,28559851265248772635984480359683555,3644649025913053013600563107300,26936159182022499016046890506032613,29856974723800339592255804840252902,29856974723799454148540266781775335,29856974740725743464459209144702440,305742966938750860027394045238614332905,29856964829951874714095794441852394,41216391921713714539212265485669867,34401264525766285732600836907079148,30506011848043778176238358955202029,29858083935000943687647064321693166,30506001937269170889557269914818031,30506001937267399876005612752737776,2341313509524280540927540774751361975096817,30506011840789484866328297576568306,233962301555043439782256570371100022259,244597423605431251003163463579737822708,312789802705347792644835845808676614673694116595340481131464490939616051750744387624643901938874514559495037587133941,1269232338501753784280145374108639786889889920920589814,168823957093254055133703095283208956804547094124023,2562364212208402831307257713678477318355214921099702487026916216056972105758767914486861245705649248887295439320255665657,30506011848043777960030392737830394,26611551472501989515868194491078140,35374939035030261663501614721930750,233962301564917945434092949509619324415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1267202207279292942564221934097268149665006507860820834506712024906946290787464139178385689489488112858075617232052096155388435595408834264745053620083642865747696000497946866180016983258411836990421350527750364775453541376728761307984666896548133739538441806943766852899626703278439696474523704811577823527166407351487341024627782999340611218951986974764393620018602937911555252239031165405593375466219753004117031528075519883441735321730614809009574020029158001418710606158257269329040287981551251202429545822842210792551896168284043931727425579412113117437736809171386588738643765640394703055347826778540544304598839603608569341250024824484750654226093498970188933129140334453927193504153716095217473464927169326748951701212587012818997132943863112871533264438134971832789635363334722599688699571850694704298128424843432834614841900259521446583077276355943630923572208493758846417008976408514150455727965300527447521163480273348329928866516404256237129171484559135429322424517509649198798877837407838759928522489076392123538542409786892564234719163218423816675405713796482113219208002080432139152292936717534374643339702945040578810766919989142533706873186997409275678047574059450281117787083500662860921206398356649355932874484198225272866558158210504987466975523251012880515161818378268491882098293637479244254044941326922744734389258179573284133929282152061913757627022748008287178366586448373564437354003567028530418024955168422598414164957647843089674362986808918068970704717948516964389221602176732354202064375890316985572595199814872502931088971257736959891028512529661183169121174700075368329327630455649117722895490233169700035475266681492916696073809225246675895737594450257897370873462185407977165414228220817149334737419465394364373437874514407885548755660786084927152523626135639944334296045249917621558423062640727725884527108350128235300156610688139832577483889925401903589989486089445033633830507694002244469795068995068899506678634885689624759343909412963514911681728144262367387500992242734075565986216005391414753618438482292507831084120497426458373494944608895130168298710413979785327911825240448054554395915587052503813487263374384498542808180270067202763878752508433897049146389146659982038122319368029512929882648514423280890832390091685169415014359502442112195852681494268439840399715363774439097391518466361282047349777405308250972017295074939739440990029583711443625920768496535108521075829890467667914492076667092385603199327945751389631109448594429878744279549790930112841207835803956820813080879734265818994750040321791501037506513569171761517554229588369633498955264936216439070653842104305248226614752528774292373545169161021581522538243547911533168436270419048386873056953737475602847881345693789381476027080894839344122538440962430615539849003596251493239948292226103593728081219735440685715167311955918224083027866277058605863275683538140992918197008457782740734264045917037375763538579674157661457273998850824886586726533693463427402746419304611570558556439492206429685362767476000770071879961726396806251405567011196234160034110453305480533211064658683555449036114249384335624827981978376681297657972399863382911350891171080892903546849035998574678156012920506442296535883905424388762888355170633102030235258355188492577758688724909634188009713853476168629136065319335731956365968187811400837113630367822524585565618598356355807728829424843272710195210689026604473482395120628993902509802225095497467876526875531138658909242585194447198196685970997523955896535324031800058889988504816053397753549690694650739001764376123489763627109080764064544042593795309965947195247706626507369144974228881017868878791584329806746822667020915385449801874399583327022525157535628248146953581575780618349891421405779134952562030721871710698759927161143741591993394150129259271413247685064185050865147613471650157078131529426793010676552754352388748562959327648844563987972023991482588250622076351634253060077721043678675798138192687750358302686687902644538615417214501401315763483013394745490233457010564049899631410304036974351511138617334783217434214476639556985523296755429527942834896752699911839615144255229984876403299835612099710309563410230029977272848574158954611651401930419768765985416194097271258657793115596397099795436585161966577581428588690361393290834503932503145187434793937797924278581428441210977976055981198023154398622331132263247980510658851966250908020212687177632)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233962301564954213651403246153889748480,29856964820279139505146324918507013,2341300877963929563555027906908830953805319,28559851377683448706738262461388296,297762730957922875883280852911151650318,1341088527779806512478786399002533896846022052727232019,3308021213146746178520291153428,297762730888598233683335595109912679957,30830976061325863755319075576911383,29856974740727514964384231824332314,9926830967240258753849755876895694371639847963395853839187166753479267662120702627238058215953338461640037916,2562355592568517052431358029181057821218483192826156393447169322563290920649744703980060057119256145199653082512534640158,44708187053589442456120337452567210198036367306229973322239547990327968646256796715809189446083010745219730591761379769816610,10055266889735702827758687597766747629399560907246842000738674900541253687319749453493893846749707962572445220,7602057936872654852432700430013319804888357645171176871464,91714892801540740355956259979051239932860737852972,354247131342993247830427383323773179438,49477433819477179411165545513860360103719443373741935590253605461943391794,157130338340923956260304210153492876997173915686452,1481023850745307100354381416260042961983029,29856974723800339718400574065514040,37321812696675042520708286523020860,171958756250110309025239811433325660021291949251746482330821849696553512861210684138023380001774766960137909110728520388562753087,36997244631460116396829827500611136,37321812696675042628810070742701634,3308016377443467720003592459843,3479275619725248328983523385117586881175983685,244591987919657472651178308204752180806,674797538664084469082740258471256966132863477010215677573464781427165280946247972538709783766549011654744441991829063,36347989616469660892359595926787656,253903155390880393487528392234463106633,353584951541336113086410922290035365451,26611719851690145441419647567271500,26611719851689850257485671195481677,297767842154862020560867822343540446798,30506011848043777960030392469329488,82372746418955623133317695092868436795261946766471053084995801288360977012978701584051841531654706602189248370257,2341268975356205881830385713793776831862354,233962301564954213651421258353375974996,82372746418955623667326691706399251834095269034102862848201928562854866331064816556960016917188216829090151372374,2341280274929994897358997897899396608464471,3644650234838800511252675728986,26773880095735248403402004212553307,2562359286957628228239927383151153805338192378404848086804319266253203148705766567676737100906571474515272047329997330012,233962301564954213651349218352329397853,2562356824332240993903389945361652907516559435147859247288943955982789326240697527790367156866861649764490385500913374815,281815159004980933183323050757386933856,8141604095638547892120304075643675190909192072249525737062,3211666673355196804509224523548354820213675624,61873882743110768079272927116355900239228074247995471080003178,4516285765982921018718397142639,200727545178486508832921899180687038064,3288099320875715681430851163761,43486476661956663344217073532376690,34238985495089327422093531833013875,37159860451945310204367207345002101,10986215180696546966474573533091207212052285381694469871225,2562359286957628273038377076588058213116840014169659930762493570912665788152791951790266845312990745459295988970197980795,281815159004974888111430989679873496700,233962301564954217783582020451196475009,37322139518890485843187749662103171,29856974723799896564089489206974085,281815159173344405303593612030386640518,36997412994932236667391094057834120,29856974740725743986881163159967377,253903155390880392306648525745857992339,35957838158070603951602345933139628638858858880046782633809557,3666789717468756055520180534594975302442822852179804280407148453795485,7405832655303098032860191660972618321080153553078332102302,4575714142308980684023291909792,353595011675925481313622101479824365217,47489730822237565450709589855320293242477733425583309436134607643176474280,37321971167507623768772758745552553,171958012562145419995565990529697982164297594886962347167108757158081492186049150677133068570255416715597637895524668314929436330,16414829489969283978913743081716961676645406380,3724019843887875353464639559341,30506011840789485172599468301457070,30506011845625926573037906215737008,30506011845625926320820933382346417,3724022261739514582722989004466,29856905399157254167244872430818995,30506011848043777833923005833189045,233962301564946960096377471987784619702,233962301564917944548577176378059790007,233962301564946960096413500785340454584,30506011840789780518643240049317561,4516285765835455165716335204027,26449272401930183902095359579625149,3723878398533350242383841367743,20990968330339716457497177662874426815175498306353749332816698960592188434314725638144732197431604663616207899767378737731264,134470283546630348015702813886870229444198434117316,1677031148742631301095789977472634523883206,163707095806940261822744489964713272613484205709002,29856974723799896564157659196331724,180786690857339584945564070951157765839,3248480403915305045320213468883,348928272010818129802198241841128773333,200727545010089187232423986059018802902,204715715527663444600999124053932512983,38875111319332704680606532788704320713403996786970455017035030786642089692,3723877189607836898926196954845,156864157617870762744337563727712851680,44866938387828230500183356050052833,99064256226,2703965711783543760327469995749,1229689316243118078866436304697034447311048350931596670301303066084366483157234538984774471857397567690471,245263012109722632767888566563999061739,99062617836,446096283949101959950210799,311059148814575586827084950650304993009,353583896776798888393265819896591226611,26611551472501694385977413647636213,11683460271360928952060639893886712,52093929536524157818621,312788600123096048743561732626268713341666535702823132108110701449948852274112318654888306245874586777859428649637630,2337505251030925999026462627585,43243127347496064133614159702169346,26449272401930184010181749831210755,236968727547448260767086522290024252662352056466834517009813837576,8632056586070623952632437301336006026901055831120265713420,28559851264039846780347651235780366,233962301555014424824607943530302183185,289791500574969112473386983034631886611,446104400660633770826766100,22068687926168621525962682699880213,180786690877151461277913056608269047575,249905249059174629048298761330619094809,3644641772358171363418626856731,29857420391886331842123347839522589,2308629782487614741473922008970908514129695,285803329829580036330057194135986018081,297762730957922875883280852911151650595,30505982130228099601562316544186151,121319087369427989526499044688662689905019254314793,45369243022379691128470935908732432426399914203054243908386576288821161335609677953934012198825588865165568789478653506459437,10293790745798670195707487220144028282167298361662778818985180967781175322294860196529261184450958571488778031,7405832655303098032862185503273322958962461807224272721712,30506001942105612253966901412796209,271179793743946081863423007803809994546,204715715923878005484186006542571312947,200727545634048443732645679314963470133,2429152456890076718429576591680487019616467475614536129013529126768010136378186999106350816923082204735677145895018690371026681960249,3644650234838908665820970751803,29856964829951874155576872342689597,24941062414879459703641316331618692601720745662052148789415687155018755852880738669199572337973755806455114426032570377501971971315963715,297767842154853557047076794422966359876,993845963730354090201080174089524756296421469681981253,204715715884256666982841400419165542215,40729594281769365617581106336044872,157129178440825475785569305188822543174088672089930,281815159173355285635898075109173499724,30506011845625926572996116450416462,281815159094115033863545688613008447312,281811264772427466086040704641112741714,19914371984280752450276400072592597764486571597561891083544396689228626163215282313048,30506011845625926320801133582128986,904032306555553959089378854991524403604803207920097119,1644360053834293268931615558167771929417569,22068687852419423748623281525495651,34400957516636542958292661924271972,354244615769565360657607717522465986406,297767842154853557047076814216054708072,2308629782974481707271758689410057663420265,3723877189608053087101741963115,2562355592568406964497790138617578569285801412275508035501091095336931542049852891966638477538987997572650975250111108973,3044563280917636032145766155581989647607577767778143428163362161745830597208676882943018477251342355050782935454948663463309880694639,29856964832369726425382651124258673,3723869935610413561348873787251,10544838494668413763817148472316243839324755123876230600566,353584464694173729691511836379152717688,37322139546697403061859105378801530,353584464743682867896637870471059150716,3723878398533908730527935534974,289791500624483086086589599843102627712,30506011848043778176200975827376001,353584951580955029456525739244800513923,22068856289649154070303106226591623,29856974740725743986942751649830792,289792230989307687936742755783931467657,30505942512518736502702754286442379,37321961263987309521768161523144589,200728924837970407902619165202551576462,2562355592568076698452147872030863410892376789566676021793133610086303119090535189163059807100846042376795503441242855313,5427439863651072216480057661330,2592649582979215071344325511163842636104810356908644221347840689113039493886149695286916893983164690099984553091696531347,1043790503142994528071204994308407449913766295278011956439200392837021590382253722436402390923783780276116,289786957275600183955413381805773592470,350936555684355638941192705867319154584,697754600885477211883748728502318361967122274891102690549785204634,29856974740725743986942745207379867,41216391921714895004714603023603612,180789044280397931634582743388680099742,24502874167286566609022247913330592,29856964829951874786153388748281761,180786690887050145888953636101090940835,4555904683533627465186666747813,1256566253149251729393125612063855778648508096898412464720102935295931985611396470329345001776656853079975,10055266889735702827758687597826033179089066799303710345063123109362127919468557422282096129761759484948092841,29856826167367962137818615895332779,30506011840789780536692823468316588,2308629782568744379888528384419723834824621,5659280636665657220886245815753068578748771280612306838693013676164868935358781231986590511006859161408815255654825564079,2308629782568744379888528690664498496018353,353583896776796470836774495817057769395,20991079307323585645392306662921141210672109892028737931735596518904235369876291171865398765973558632259776295857958980523956,30506011840789337598627087415744437,354245183993957793293813470082250151863,180786691055417244786286724494137726904,233962301564917944991317048532981880763,455767690506018993347860414,2703702151933648721566110947263,220660610242190476886619678899851106240,119487048964746582859553873920511836875124918521618296187287137560177978043919595416692331214054463427,14385572622211831532748351715014721468390849951839601715210726978560586964554529661658966557562823,167502038204720104756529083238304880585,951960968213070356757313461906547356823964308470908506200940008685206577198141255761754666670547179509707,162184233775764140360870569237741705165,30506011840789780320504644432992206,25152079700950013273931205525051343,29856964820279730161315023364265937,233962301555033768375591571344690517973,233962301555033768375573541551139198934,2308629783948037364619671061099467362277335,4516285765982921018702288820184,29856964820279139865504664390113241,29856964820280025435358374872520666,244591987909753951450929009756027131867,74544300345809728956248663493119725904984661039070,253903155390880393044860584262595712992,233962301564954213651295159763369727969,1003521578864301699970268265591165996525488352896768681493382750312546430650182694995799746913677898979327]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7494263197790860873590206164226263914148792981915197049387980205587618657678124967677408644451078531261267319707054289957336839235879101289840624423260962637849363186409117083399075631215707079109735588491069286364259096566461824770780356106730114387313360977630553639642196178505654471177500564992164146548988272145366096458330624467251601399556005303863299611609631561037386295157041837440130425894654855362429664769242993906242446393701100263785297604085355225558094264241637754948862377297897298431301011114367832485818097747994101421472104946891838546820199107260022107725416100262634176623945540052848210540277894337520105492883605592482656011262116938230247335827405504592786601081291440050878596304050014883380008591950213369964366999584815078240405652226266050044217736860707117895054473174995395838832218619789829063367306495994957977186273804425680482549983973812848888399567057340429956909022194356960004627737029908253521159890892646078940338520495797271313042901811009460089717666793141726493432905608158601630756100568207989726918605448572178738363960268204294537975585627666362699289769958521034130716430521525806270917493726329330687932926531483402898304591390133542382439301133438760003705133711220857151278525664813061968867127696594690571377814612251905233278099849175785665548940397749191908508997168344365726794278862836819142166818527803151280809737862439335629823460534115183844384827219834136418239159981488874717054709045665726087723317725295010748087877272717659153623536388754836105579177870025281153911550217045127335614738812257562222554559840258147891445515464139642791262228628522072246981868663732029218468780212498354635355253077701004173457602611060057368817272306518040078818573999580315038764138038149014944532772240368853027425533749954170227945175401429090810492530796259688189418262679094094882618600303964410700388975082245933560103299243007126327266534806802125691255953053165872041137102923826878753128132071953653418142488431000019589632882611432422026015465493353243840664591469056481289503776925062913709659246330425417545078438889294241722224285304341493489539368440904318098180953201685699250171232561954020938952438590333706106388333191156947795998020068769439208229429791229610037398703259474179089822570710496082842236566568098314638246750750451574345142794918326691977953265745929165147252588100451955891168064676436297705634270920369442464152704286568875004853905976235282691462319556752946714597401705077370230453002382118069956324344077412761545468853433327751029279502195214864093587206118385545186635667618054788185777341332319262533003902239018126638836016462335579308700363117312518759464096583049574960544062715398927634028153920942813121729787605725029313258490989919171337687836376052431614554641221459653717413167762473298525505973069463031116982067228790501062528151002905621939798969289046787673468218319067347789213911759276160584062605930363719717886409373154974113802003659976966117824898910552034625916856132706720970196018833447540869445039266071359883927993853130297962996746959967491692596558311850123767724821515149043617296400588906667369727380224597832129355890559432747045774564514276570971397432843272970503823721616633725431671381575307505497255621718685152355947999789392544684499231686229149387777344683328139629857974147446859182878978689852601723217128814543263238450141297799577315661482094029073234882224005054153649858569609175206741654519606972342097974658178229978709465639063277055253739740071422068111570674465716584469991778672545415314057234758552819025774908984939191010326407152310553660149724261014302943271967587513918793479450996449362051485495446399357088847541528124792265346511729575946265360368200113314238386962565401132510070735642509941167067845554804177691741320)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [297767842154862019085020181464122136581,271179956003212031039719917882912282648,29856964829951874587979611712690206,9099754947941480268371354542718260082438838447,271180037271499730046202059476307810494,35537218124944732582975341588060351,297762730938119463065245336917692651843,297762730938118252958780025388350314821,11539940146040692951683510446155134079619013271293736066032350766728286555784936330340920483401309474565333967765189126498456370633873798,4660951425692828042000396870974515903460994173741630605641080704227789765263488861434238938598795087049759134,29857420400348812579478538015906207,30506011848043777960030392468412832,233962301564954213651421278145392122273,22068687851210498055109441380161955,3723877190198438969444136556964,7963596158514609932355394919552562196514003021281217572863737733275739578600593199624589925802959447504558501,3723874771756359746468746926502,157130338172143902267518732275659071711016882805160,30506011848043777960050183677712809,37484250250168539914656309943146923,30506011848043778122126993704917421,233962301564954213651331188547771996590,26449272401929003310474641363016111,312791155337426102845990921560254335231200987310419459452405834112387008264641461093448401499219982933603145497025023]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 58998852748410558900131119749254716794245642501471389592574271413930931768444732354698827140600989544950315781821076361833454570376211361674824050452831899209003429854498685941795812289475531488351450080900860806021646149443053317258068295066252687376783536760461881595097587679056049772439615851936768370777870716135963325442598187294296904748807998292824318348397396310183363534486683098972015224213676651738736508098344372040040267335725049848179183710747858772212578006087313020448092022348120560055477136168894283281619473719509927598391694543846059523448394966247225385779507573960474126003002688340672864462827775910281413184818621202064953586455930790128598704249850302374216389261050004536739394759666691411573361377171146382296651094635525160470300222870301472257760661017104302983741571712813002891877762556748107352008398598389109279865776817330275367976994039778629608106198559106098751359926856449431791590526102295631145565873540265756510444279657471168787124478610843890625941521235945917041052810622934356365315745435308883464784951517451613851580708048212769004001549780945061358331914150749612342103533290278108272926328522296427522776079019836900693796742409478705021072984126364286080177217563192653014902012735513043871106669369464272814433865690949673814510275330402421405305493371283681802162977762462978130829747343031747113779734080351798582778003483913356767341986985728463648437986262568691993057277224363102246433337088694055803421021820925963634735811250545262837811219120324007465165635539512627380335539390128531033867598413421033998187137521811752366249328922601304443326650502586315700920237770821482722499857688382201289252320665100481263006863794739105694254811472625067579551838212071728801989794859381433811734910507058370853031776823997565462308222369330768749907129979518669707995936539924002032863874981446998542061264187178687454482248680349187297248748385118343698120094510430792605643543370336195505578720482711091190461099800401906100847586155355013923375508286158802107365479448336097736389911842963810015809517090792589940557911781627754614716035881577718906725763204226073418851258231227474257351177140658585465477075452107061684581510774767263307571789262267146000656922814678629072192254048438360788248572059534521248300634535614213400713103456577863698954563888144607535812600156910338876004506524009988893910778094002075675844428404509481198259880172073765391513422550355564330776903538842050892745426176455255879531283748216544774577971667686306719105407392237382323910104373277205595868637994307372410478134116286184428983060763381232584146061721791364880450383369340259962434456614303681545399831000708452991458006760617604991095874973305679468797011767032659867685625021659602298781314970983956960167367157229566955924010993621095412392608191536482148502483431328572)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723877189607710771739761482282,82372746418955623400328312216285491534717555762908848522863863268273270087684615579182551194608148076219890506374,271179956122054274515806374113321949883,81961442204411054345119183073765259739596781097477068815080153,233962301555033768375663628940072196898,36348613544294975482225925896018724,26286993318060046896767398479764261,289791500822568000662839593871653608231,34400789148326948359692400328973098,233962301555043439782094429789128497964,30506011848043778176238367545793325,2901971893439053865579837921443282954591022,253903155390880393487528392241174223663,253903155390880393487528398838243990320,271179956122074826697839982942993783602,233962301564954213651349202946281675572,28559851264043978941089957041675061,233962301564954217193286192484198161206,281812643986184034713948628240204831543,904040344814216246511890287541567807235314452946590523,1478787559276519576472679436175409020180375385850452797,49477433819469345465588163026275011974960641417940607108774815818843429694,568963797081644048095751556338873864688407805119420138253410586836276398470718132128341642072513442847611,28559851377683448706738260313906044,281815158975264327168581900466495167358,29856974723800044570442618959862655,289792230989302851790598324310127549312,225985959915694349484388860583334747010,1287211729547928504647561370817046115738516938911128453,30506011840787713942842035893083015,281811021314183953288591506789509634952,119857585710319015125355296985217002404918193134473,27748455873707955892752051551673226,2308629783948027463517798767140080752794508,33103002145452433817909320525552526,271180036974392908297564157524103142287,271179956003212031039557772898600754064,244591987919657471765212120125478968209,30506011848043777960030401059363731,30505942506474107620828778805762966,180786691055414826935007816193742740375,81320599283632200178784364251228608816384632740749751480099847423678611276494238974808378039786907051724011314072,218001829662727834746766376423557012377,37321971167507623768772767603923866,1774997241655212254364048418374820850408347,26936109651121710621469832621759391,4516285765982884989921915050913,22068687892318255800852101250423714,38013280590585171449986088078054615311860338329403293974895392419792882413718602927082517390457399648784390745577945261251491,271180037271499726651875011740520160164,467725722168228990297598725430587847305389067205243323373714318620871252581286,57095425069363890417187344412913555579270639580091127578867633221383822247,4536115777825355249546074102696,54455112777958980426665,19148456740462739592814643741039531,21905774902143333542426947486849964,32291636405231357677767748917238701,26449242675652024806357864512854958,23853123972658047144816119916895151,23853123972656866553195402505591728,36835133924361464179372770690440113,3288105366537777359709937376179,3644649025912980896623501024180,3644649027684030461684249828278,3644650234838854561045811731384,36347989618887069755918813199604665,36348613544293647046421249882332090,3644650234838854558846250687421,3644649025913052998207131884478,3723877189608053087104158899135,5437272044353652465894066199489,5476886125610784634690838174658,5387754442782237254898101230531,5278687557543279717963870378948,5159845313771883211573554453445,5427395123654208079483262868422,5397655544949697129464526445511,5516497788721093635854842371016,5318340325017457846589978450889,5120262671966055852052971723722,5199490834480320189646515674059,5358043881839388128300522249164,5437269626206829298261298420685,5476883707463961467058070395854,219331625744263154920669218513753316303,38182202163463873137641813064730067546590153284036026065147792129169579983792691689228374282844472664526233377744,281815159094115033715935707226313071569,281815159173355285193176217340144262098,34400779244806634040597222914268115,37322139526144040796913117822327764,29856974740725743968868964479966165,29856964829951874786153388479781846,28559851264042208053658877703494615,3723877189607998975727633210328,3723877189607836898917606005721,34400957528725801118401359754042330,3723869935315211555790528486363,29856964820279730161315023095765980,163707095676245912167810699408232620657322509999069,312787998896194857548630014231442162409247723821714421626613796525106772488226581021026685104192640558621214495579102,312787998896194852080069260638568579753197311043975482000648206465739836694322962268187206698552208803304022500023263,180786690887050145741343654714395565024,312787547920907800104021957035017506182802849627329231435970958231880287787251329139432923156063299025721194155449313,312787698282744261951097405439156358502963473452842267882284009546362087196222867153851430166921022431813889853332450,22068687872975737888951016173575139,751328401830221744995993681748387757529995169008557028,16414829489969284127477428128339126327112670181,20608393199860114152063366123438593359930072038,5457542364940117487319377130440333276066763015547523751753118414033210554504132400591083677519468181079484624164205206503,20991059112562293582182594169107136233067864898894833827160423787116424800167568450239968377535470752365051036977639800806376,993848156205877428237179536917616913653569662451260393,1341090720299871455868478204582732670669390417730378730,5538237673630333389705924793542360956828284657730862007471452851006268707469335882151964338609431633286173970992306691051,690804603296008199706762371272078365042443178892930222498724251852284419772055250649365872710842783817773575005379564,1287211731688832716795413882423629771671471279035390957,122047519106602082881585457265569086092315010898926,904032306555553959089378864863612351303845885512195055,904032306555553959089622253817544306495953584504708080,137396854853381059034636891753295184823374985567217,447606166683197760683615782468577704922341420401486074406953393138,4745496987223230551831852147058632899585438912133537186386656543185907,19914371984280752450276400072592597764486571597561891083633529581278177098210635521012,4660951425692828042000396749528054699527436739538289821617786069405433532451872329072143653452366383729974261,14585821406829416852972884999968116979134853500810537912393262129293920063846464713223619253214198,14185323837594246212523818430061325957646846402868665518028191827827253865262594610094313861913591,55635704398676391730168,330041766593454182076881913,27422946905149825990960749471702010,26773830569670458164952863059581947,8762981469831269181649889574099964,43567665721489318332967196431588349,44866938387828230500183354170776574,3644641772358171295239509679103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 35513035244344038420032861914144367530883751184946139228427455319389020293294843875435696800475869571146630286284499736699801024498806195705330631239935145759137656949365235200449917734095149708198497392120327335931176189548842896140177353623186537838165375158000336249361436619682826933122193362270026446553839592450556374602738063355299940608626502118604759202988267390900188374171017850918226901787774649818110769851472240302471942109425882689441104263242576287185306278607292148536751316047399816867499021275265387769231656946586355530525086909180015931023819851978417725059993070237587959515653923224205983337619158363898260081788887891291966180464601696607909413382076038426556023581907839202675756760783502995644228320090838561265060787932955515202636622985488752823069539967850030554453028340272955549524421372807587046308083469262420971409390848961523218925093145043496275559304991048871163645583510202206630924220681905503379522637180820630789002179203648912122060487619063691598749279111701490808014328631608003573816645765804114347301815310018924078778674798365174153995644130630387074165385217298575114673039968852056465191917991133607924293337866327346219469911452493855106412538301621940724672722240087752615335432359432980978788448010494064423986028021417255798512570082902539327621400586575691744595981766560934664236023400045756172445459523312993992960384880901028696580736266539872242371033258765292191730091385901213581270639325437497983943270865531482275995332956106546399533935873216542866853859875146714844227894985102821675334589373520267032330998013156618135174538778330114599446204616076779353156436947517596699655430845799215935483318332853442525739410471649607307081123303179705298885344812901452471718873931808452909777812213024858759874175559400794666206131142312017541083734310256023338843519956715626511881469821842900440942735592738434022517835722461805343774023028674511451373474252926405938538026365698876976566913948490644934557257540646857159564559931373857266366531744749447030181290337404412376483309694663597028022839716135322484666386947847719534461918782579264028223075228285054375549378986115331116793397315369074615547210787829986744131214779930360970817321925604295756843309171058530711425690344958859714426282466419170360250437184181443200045446694081673092090883554917307332972663090464361987084588940063827428395957467752323596920781301326535551679491875700333419698469149767753653381507683598704508220976332609172026457520782789424394015549224974054061673657076629182727852337079190069398888273673711015380660673676528123509471234974782417683648674884567131889038815568928240344563591707889576748621858809305526888094687882824349122080370244894141025182973231795814450746497900050561057705002820164557266267250304884625368711435732408664892330931586081945622581920509729944736125042203311883121973846687885529242326386542774072466278186138751914675513635905353758549980029563373841316637569560098235994337359742765791312189751971730992107987285489604001963960780539838205085167184272488996957901194437343526177366528590623987636054420020265602658709310395617564299886000877098671556811952839782177136745049187203036526676095879757835179015934809507302373603059374740965468601013243892907482192358117625218294485941412168641440149782151666937455437621661701354631281548723232708589366071333118771531788866269365411304)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38182073720813940442385492802126160422705425979898587821626676045749915554501280515861193562613890790171963661313,91714892801540740355956259979051239862490114399234,2562385144975188253885250892692682012713349967276319770634063790906260134543421255853649544823157976853628851965850131459,676054403519327806360586522649213983987827717008067503039060384581847588795602702362091961182965506898333074259549188,110355506171332270396682402819027104447519955098629,16772077008469367557939073700137227937635113990,2430953611362396539340380868236401094297677196968004233141626540062892783187368967,44866740315003650334097568948263946,233962301555014424824607952326395206667,666178349331514981677584435199983649653220660373863722806411978983589193467095558289355191645723917759404086418054156,1053717844979177208324426795761812552790788022872185869,128627666623434717813040380341575231875032212708366,233962301564937288689874613543615077391,43893095500582367861899587016170512,359572968685800409627670015769797958674,21905774932368840270103697900542998,81320599283632199477909538049848482140905892647898376348849639328364178202049682245534943459645268243809881398295,26773880087272767395863820668869656,33103021952493062383989320865029146,28559851264042208053654481267596317,3550906373524836736879734852417551447490360612756604622139852891982240485904212790675768074281689732502658833546871938079,29856905399157844589200000361733154,30506011840789337598651277476895780,44708187053589442456120339366445005851234710953693447075293650745933019125119486800632631434497503481859105404222315071380535,9762162701433476832099597008169797280623143551792871389110813702221492564630353105700682598411829327171787947,271180036964489387983281088936362646700,37402674907395443577681513712721127,44542201954304300019425623144570118,15387444014553402653005797638106555253027742007465173498268409447424426731218143641558724693990810,4650379954429028284818348968350165217635665969024503324463718477078866091037019812564994929779228001205821823635303800247,1625066077837753022867876760681760420814226462114678757381187608191080696438261781575432501424687117669364167096971086608307038161152699181145599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2166543436987566815591896729120586719487782900631381424958716026105209326663684878578889274209160698666516815338812709220611941190344019610500122159939255935656140003108027804301099339558039014490051170084390443247632419476753638841695576030194563951269210680790375390539815703893817062295986709963767706965714590394473473640660988232589435597754832930557510062571462764558712769456916460302063158149449158550603472399016901894000311465525743219061921695194689234340669113660460080458426838972757208724455255047781819797270719235630788014080461684121152231747648160762518123310560133981251834670072267379874847902239638734279526024207930514079047750093862285434328700875444231542761062633419263998074613214296893675674601532161189506088786487050543893281917758077186234225181482380998569010598510045418868135491675620459568189832519200344346802533573373326426775049180870788754911036630123285435426385220025909287146529917272737009661024551583613914068369863458826951977937283457735101871166072691349836011602663529921303278720358175723173516142746865792996158429069295845171121660431672965860370808095216136758558344298324785232026907204722756368054198444040322411968405087919143730597053883044906308783995201554903267340582889583339466487894863520277136060574119151818965163527967694668541445525105808741576142641747092949434728895480852542231880374506263753479152060854413990597394774583422528709000069780805185911631765065893442653664561160882301683017043200258181059775198554509211586967343967315005035594130239100351203912566726039168951306442479107076393811805374747174421613105928330094596468145605110508447694534513210006430467421115194070004427781097678987665008355896757398117202430917064711191068498052086662645989133043885033631586671718539281929274981480076767867253287759449460173925627272069259428738454330380496377424968588681345617315260173102518163366201068276320006613692831902079287391385117078274127802673894634711433202392684296756581619325172514651905097935294730652977346112073557253014659551773779333105715532139222798389665651036163010414139302770829215291630433058873773449179413250438648662041258996134996010246223755979302760604415448955196344279521905202975023520028858291111803683824061739968660211081380886642466047347434808672291937605276905257698354579586976366741863903008596455704196578569512372179541585437711330373414062904957365254667541743848008093580661480918357531329237391715137932546114177775182369600614876424435428418234000502978080133374891334084671586881764912260541965395036522677416926435802704148000233039187278437296733605089274460603894569303782275583396970968653905924758309614729951810465037136677915892557763995230129036446615687421011325569414030734117951684951600721965027203272665240345034756870355239724153864807775102702312169072742472756906875247431573864527982398)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5279133646005376947520297606769,8458991854100338566909781432871474548992769940591996371471358572109148777746255688217695965367817928171429493,1032591779732478683943277764115260592962957892666926483635601790748803997761762554683636375134405195308747,38182550829008197860110573262464126790769973000150555219055154532715114233088135703190591904393001294281205456588,30505982130226771309921205776719566,364890529676327156737889051153925381840,49477433819477179411153569969444070685207682380222658367190544750686248657,666203901970229185463791182137206283952923627325154218098429215554257776586779106103423643370704014867317202566094546,3495972896744041673226151108307,244591987919674398055284646012853329620,244591987919674398055284643804702351061,666178349331514978123034943856481499813016427577850821269603605204275083728125517483477063461171750904238850953027286,43893184654028370315877685861261015,224648781046991001295409323354884251358,3000337306147829486226624487354704697799563219791971051359387755699149811961685460432274569382471773902574358919523207197232747093727,194750936535881156862761511874672274102826211319524,30506011848043777960028198278012645,22554891214652225171886366141914854,68035213475583101443815,2703749302401941072917420941034,38096901107907992934838374831767510152856080922485658450746226085270970687034036361914905763792932074065334322286500243414787,3000304813924851507927488931262843320989935721403847992151809798655274612828821750049022578342939222105632933840523488423813318811398,366248146231060975088804801179546303831773792068194667257407247811760902613993930875688946003766763265926905752949848184046329607,2510051023758872694104401504627316726439695,102822354706,38182514079275647620473031611347965123719720410635113981473660815935540912977008636893279417893802672332313042707,1916619174419807798114132887580367580012308,244591987919657471765518364900140162837,9991675835614252638611677436961386096025935642,244591987919657472651088220817162936091,8458991854373744907503678791143722402047740120670198146456957958176458559375134753131707155351320154033200931,38182514079275647620456733333030145882802098063775737518162340386227590183195036251462253797489402729431159643940,2896563935017990779398043879188531699064613,13045727517036719166927110706241671148081301497456006078246,38182514079275647486998288287300044446212653744828011944020606191193337215685411595252706704838916386504885509927,38182514079275647887544752353781549478789372212727836269743020579987523618943589718271133157817303747159184744232,38182550829008197860110576246403545249489825932444044099980195135452019017174440345974453263349983369481458655017,38182514079275647887520297974386609738749873968552875348496959564820110364213884556428762983102733751261174275882,38182550829008197860110563314785200883765696104236506835741711138271692213366064226740474305275591338857395756843,4660955911744498538043598218303385441714401112086681484615936744238831280235274865465764874290566629351857964,4640293040842751298145200755296011166447101613147359036318012706930552544871770506518515560862478850244259805898312097581,38013280590585171449986091359130951270995810208381167936280835960291032302508193762920962156120231547140210632412363491483438,38182514079275647820746263644588717640008079644585026144334868010332634114606097698402492644382996352659462659887,38182514079275647286708758970387945508579956474796383647948328416337834632430243833280283531189385427250122432304,38182514097194426144064478139840995760001873772066456514084940053309704238406462011329396050013768086817616273201,4595523601084369933840924712754,4660951425692827997175658562503802018360468529905193134233285871718574688014235769762582459732581717993692979,4660951425692827997175658562518625216028131263006842083530983866602629108452722350164502546881108772661600052,38013280590585171449986091358930702486378224888156634651327440449547028753537257565738427005386898447848275580847710795833141,38013280590585171449986091359130975715427526222214203157629096872828964920128917754155969789805623799715807792452837692251958,38182514079275647219959164097859505433735528156984716030155242444355195818124734784796055213619299600125768343351,38182514083755957690973205460840909784836133822782182111819384620448873613529772456072316443174361011513519611704,38013280593050051438140207275952801363852033353675392730418942540957952967745438604551043359555844942830879550146533352644409,38013280590585171449986089445286591530292092396274754429710402188805712888568035881606689181096749500261874971878807797079866,20990019192112996404747888189963344216354921600940040479635023734132036102868491094538878006620361650502857291866872234417274322719711035,4640293040842751298145200755271565242518544939223995088045422990182474759449026024586212113921819043951245692173333667644,38013280593050051438140207275952801363852033353666346252470067773872038122729277081116873596134967583468032050710720337256253,37682752606189445923608942236943441860618977611678510223395148527802318475899415368285825677189376629619668693534561693441854,312791155502564727900130119219324647296612087386168831188814751339969056164265899860193505198885838891567651108265791,2595390792453433684315744231421144479169892191776842746527346588338614253316940826052936882459743350040029984657259031859376938917696,38013280593050051438140208916390869395542692646876051812034352701287043910259328391679836037285109235575571628386077305315137,312787698282744261950863765550867990673124378167667045390130593439311037064092339644912368082226377576833735626694466,38013280590585021143260793833804411159029095049505313798402850834138850168190676352140868816269735666792908800622905482387267,38013280590585171449986091359097576473559545988343745722121936708500365044346371063390539630998009363924888123818254708875076,2595390792618768305841177123816275460110620942010445085327911468274831562190909481326075191827364588734537862126177685509922474794821,38178544582783034213174665783571628430929922625294221967497457439076533596988573102728070865239758721449490303603344322699078,38013280590585171449986091359130971641355573553242030620737708535540741568749835337499190616071190211802148830720381885194055,3550906373524836736876726715158722830352478534278922852384840254583828777857103373259004739903882880823893548544987078472,5538028350021403112512571183758795115200732221715658463618223554825856927108386894911848183240234521766924429715650486089,37682752606189445923608942509949248218632923408051295167765760649141957007711754778767949645466569802159345872723896986345290,308697109349897783991650955893879976159960959899581477496086574855688795607121160355270105320182582996557805343367001516498067275,308697109349903941006204457044785451274792311416532673740711493768882207210189570975349832971330764914037041554291167242928365388,281815159004974887521045105129060310862,30506001937268728167679700815880015,233962301564937288689946673336139390800,180786691213895330036846605238414876498,45367528243375334297691784413374145884407070530658450227208908335675075116521095409913209333564260534765804418490947304791891,1481004571746467187767210688394810408148820,281811021304280432974074240026029596534,36347989610424589054654002088648567,350006414237871217932465684167311190179760463879347609322887198461830692525165934916467099453909373390400047210838407954227634055,1547629763814278373590984396647749119976125570527469453,69298171339037375328397553294937289534481264202215769072194784808569874478285313660099923528206067822331091328973,417073196906122621187577364440611401929725974136275372945174690401429963775994,371650791369730738567003013726135652810641793428915108085685462133783511077474887485072802619915684311534878186459151499782103035,69296061259830173417864988287986739864576893817244311575257134894051442068225542975642751220711659917812193927167]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11065443233834863011204783639276884147057668466896189470798984774321028347371714911038545788879803334394209992155574459464363988022850593009430513498000917411896764514173863000637626595147059920428669384251110341245305399203076895248166029852333453959540810956970366991103995099621243048663671461151022392343241271181266710952935880669575211544149695945304877243563933550291176585874355872261336048276033823257457223768125451796633962912088373558343304440499286540026043859986193961514880096115380614486819474601544368100771311275116239825657245708672941848136658497423752416003925261321832392387288415875101802604141781172660634940627280925746452242957844471864450023989009622087715347826851521277558819327978443743836218914510158094894936471365798217082753732120674321719627553091521516495273242017457446529061946450274891526604986296844133799612558000634930362030465468033205049904455553273338458274228846160049800870011130383765970687106966954267642014129640123164411063601748725788750113938828548924027571568783443913024449620590092222627587736939110223913665594098224576151788672060303877410239207084786188485174456881422912436324014597626904165857427853202974317353512428235711517527322641983209683956246235090892096117041245600184994453248600769428833851976577249799160141734578709581327464212192416706327799586701371634595835883578254584368832390798439151941009447512336113400064774579646726442461004356730970607871439418624597383287631100771888427640530319603620027830913933329006095366919221608086065276069141264166282627802930175592021072408129455719820928735203901472559392672934566303782290751592470746608307049748438358050049506372168538049094513751920068110104961112375286971839234037809329069554443940441250741589283138018460439643622800447040939208540698734199513460404082641035639355741813676133489082201074543735464613618093749617734585193404445013342727465499038496156155696282751912968275098806085718989246656264520015052547870416756762949881894218646469491061774740139176394200326670380702235492962127619916026944417312278905784638160391960813053837871430026688450213670099783048690460292267027815772065327906021742799205871371313832869767840788451317283420771793303697632183904289966193867164067991434487624895149440311338199694850091669713405234357839921282061342221545007436545128479050931038757534607085309742745451675114354474525854546992565714479318438807710361613056461040828530200172985580370840214822963289581337624281722331777314863341474558069399778114018701584696211797332896724865455774547131622389835745181048144278905113156115220465886278297414988853148894267046729316238605978114963768770473592432076564384320218251896751627229704458164629361573281030639347416198109256346658535055243331776730255093847547586597745120973011923171646995735936367948079909758318885050924782328693901150083690792210992057069319159682069170659707661434046411614287701833900182241057209939299888968893914046019591913983368966762387268531365462567139099773501370599552201799688636776661730746561261629632132655198741340066440193484095906088230828)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8459249431034835855517279454948399601377107446559542123070652442452377255650062702648916446314201870036476007,45367528243375334297702983137085034905459857742061292448599516563161248364195595355418028292920161339492708805957305340371120,8459249431034835855517279454948399601377107446559943955673405157958871251022596786498616618839427111933026643,20943992887375422279838215923698651528490805616724208261424859058838102826884206951550945951611184549825656275571962504301086411210203477,567690619609340423995166812110271660770138896158396848176537760265900389689096688365327661084797828151585493219385773,24215371654360339135036997455984303333735050094437032969494733425849599767557316764972118333145988376541383908319072023890469160214438399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 932151329391562675799475981966521204278996608360535131174826126374105542327139106034747610806151376341145654863881789718027703865649378500167343523989260643312474880684263266942277698487473957126168129200004237652867459474560342148034351554697871765392336847839980831112311987243377130747056044053177092637385994480793698262367393595917291792471781512643597589850420757144982370611158800107239528548787856454439448672246738333717071013923666494909453641607343819720377604656702526379352016983307079522229632956462452899112062756048268391366714283599614603706836348777625345837238120133150195300874477263152583214402406524872344313480424497611285542609096338300365245332654962207065099264282223961770784433565329782329138954260200759831272219880540639334301143309247395085131807591829673076673323907475493315257335329696110006101278489336687184898252695200662378323688894497460493897034207562588607433035803149207382925414165696919406385759765943594666853946188784410731202971620832272107132081573216042239871601904252491974018271104460968951316243424733988589167888310498875773606928954950839260717362415381817010593662765613308918509450284478694161687098206646620971126060990477021220239138145798047246252474848426672312969743329798163030669020983359637689834007357075331680093070233141319719914769621922477003900737246282506768336356836550631514354718702200704504723115409899960554456725885199356140423463079823999933330970280342392583671699255799897924226129743614961676773616555242542615194928964766077337793443758954523556169840382264995597090296770778725789908391836177941511185544310032263673949123971893284678289153197050734213274111461026667294407143766559977754200873311035450728999157688147749675166954284346494424598321369769273576262855823298998713876826742952589270703658354375495749378871207084802209501196470860240304920143583132702514955932088903794204762300538421858951420545161532530765842660252521472622940304645577027833371905245715141539163145388007736796561674715309915125287647125020006001372823053744600091510397278562102856191346419329029405018383111608783661126705085682220449999024324762528137565345412997696989243507438333124026423663921178951966682696261939428462716945461099596552089049867600778852894601158759793811710153215849168121857348161176536642230296440738168411580112710123971558889672345204653481013642193876733624231026774070415354412584679226166866912254107415785088658335845539115896250408399689974907753475381131839626027062803424335246329756769058966620363954721161055947499587463028678344612613662871742300114793510235221633136846899458990205603195069083326361273908362904401951669665251043972085480849705676019703007634923108919785088904305406066185722745664322708205102809219612)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506011848043777960030401059267285,30830500683885788332490530710004438,253903155390880393487528392232583799513,30830530399284353119661683441017562,233962301564946962457776897199837291227,66696020751470984332238641286424865389959195665997090630247134,271179956122074826550266030353585808096,36997412991305459208547197675348706,81320599283632199644787605271001088222153107706748464932566433335825190242487615694107024104984099264835969196771,4516285765835365080527230214885,30505942508893287263437985714709223,2814896166957044781165346664106196923917032,29856964829951874786137994779206381,233962301564954213651421284744609407726,37682752606189445923608942236743168627589876188629567673690615947008748003841498418346662811798474127817089101369639654499071,102820717312,29856905399157844463046434237227777,21905774902142890748511584419685131,107066489577455947733575308234805715739897082639289666769101580,343619554556967643569565226241526113037,43243523518530599723453031593026319,1921986594551649649267268345641602916655890,1547527821621671328104104065539780591699103980951020312,850762417089918666602571138285488429269618865879511333918856028953,6670228798411354295501745248249089763760267745608138335002,150883037255315317555635079811276481310,2562387610757053458006655021630679968121829271314556154605872697258722393139608318599534241586320440536214883593516851999,312791155337426107220993103099204760911516657348036700421675646576349060258984918371566687231184382871293759781446435,2562385145877010250961147246616480862540937934997827413530232012699306420291377972582555836602668403715940973520388989733,2562385145877010250961147046367696244955617710464542460134721268695757449355180790047405103269569111780889408867693339430,2562387610756998405077064068466573718764083229222621551636812679619971657536219602663759272216064094384858707690250150696,2562385145877010250959233402256740158823125828584320843096460527379892480133496658309580813120621525380280439964694586153,2562118756123923395601550853949859228341056842032992273294914709399117079357280997603577158063111494151870050780192200750016590095146,312791155337426107220993078653280832354842733984088427831958898498563637514502986068119746571378089857180034803016491,2562387610756998405077064068466573718764083220176143602762045593705126641374696168493995851338704731537359271877234762540,2562387610756998405078704506534605409423376429881703167046973008710914171426006731456437001480356839076936947234202821421,2562385145726703525663621920076368895825779059143689535545105860517172102773967192489215986106788056414109184062379893550,2562385145877010250961147213241683426276717897575613254630980222032048258468678442160030714380485188393432379411606381359,2562385145877010250961147246636851222304282795860511870402807262408572661932952550811015787561333065654139281538782700336,312791155502564727900530669751495202633699396935663519208630388454883121718004304143961349628647637207871453919290162,16458891953818143569227199245614054489710502713,446097317110909466358948668,312791155337426107220993066421117295318265880422198308042507960760619239581814266693870765275896959397734489027355456,2562385144524194668115997990407471475531020851190644269599729297843610327642900489533206642480210833745986102380491547458,2562385145877010250957866170300892086832403817986550484959266764258683872342116712366250124729434709834252447120552469316,204324179130942971889390803170991005638781726973421642895327437003701354913268211050514844550464262571100389429258413310794410899531964195658,44623840278487657439505237056819888086503627647232689580941639254126390972958217829766188290520662483736278770368752694436684,94535326041813022784405189888666607375724385082556962073759060677289756221417760766561480745847794761458899158185607340971508909522043380557,24989711411647997950219589423768400,40288013329350044787537,13069553010992042246355860416995210182237063697913593570134,2308629783948037376709519607059730924839768,1419778840576028776751849234483297613169717141826155891672843566919842181034481619882740823151224411140718759215592433068338392965982,38182514079275647854125131174219715371309693451803111516757508305293459138748155577811569477029055519913607799648,10293790747165802116796314700434810528602938030056812707204510475250449621790937533973924838099701718860276584,2297891170954439507351533888365,2562385145877010250961147213229451263711045422274741403937821685130464268624699272634621996590635445507168466280500011886,36997412991305311526497230684726127,30506011848043778176170189234283377,38182073720813940442385492802126160425419303071398186151866621006891038394812295781462144282288677915357427639154,44715231907040337175412,16414829489969284058152785928357830932761715573,3733735970368301969457898136439,10073614878663623330592848414195027935850828122702623831106372439200030726190365654954539403352386505579537273,281812644075325389539402783025867793275,23853926181988661291393373482099581,167499928754901619193569540782799758213,16714488300617575247801397398774663,17201523622633386697143679191655305,297762730928215942750962290320453149579,289791500822568000662839604866769888140,2373951369919640836139287036107546890478478,2198832996892690588942999856017,2341280274930123644332304671070783234548626,285802113053397515004530094914728829844,18824324433768419273541641257100181,2308629783948037367038113050142697527190422,1121690325927729067881285032815872747021208,446104105512724192085255065,16414290442819995826457161944552381760980558746,36997254528935653899748888864334747,134831242885678234715287371766528706132179909976993,30506001937267399659799836700091300,244591987909763624186083913830461121445,82372746360714877564999168801269461822340887881342808748632557733794069770080360262574916724916871203478879445926,377080291967683639368019978707898396543313906885135954264605028639261041695908618966202879041855504705397057707733899726188290986,45284896247276553222876548874182987660366052985460388752948913855151561618362477296145800398356885881707897310549275136074668,1341088526397160310835069669588679547165597692532630448,271180037053621070811828468729099592626,204324179130942971889390806866582588967201632593638479365137642797064242402531606386899875908148027093644157739220014180774116098830808228788,10055266896845168839516320201669823963021154301790254889288550818161231845424681277172841416276016405028119477,5538237673630333380746124604565427397200274724455491019995309703464300901217025458176172349979781732240397705291141063607,276217281201595042776046075590019694237885308460334798818733583326858857077609586172635459944785410819305405992367046134253855673,297762730938118252958780045181438665659,2874789849028111927086267061456296900633532,157130338308266154443240226799142852143397593162688,4516285765982921018684301681601,37484250250169572950358640015123394,316820165114595737903858674928611067367356141349966397189451297813644052643658249150133177513116831482044485275187655999907537860,875483959606675706533299014304524932528477456270128148523582038986,5124464893285100499112581342395087680803868527320596878266096380647211492059388668170215856965410635026027917134801249228,2484603157134956544078108376310720678879505800448259140902461905606434446919295500540471696952805797798147633518065980291381301715930,10055266889735702725905893163220352622467688400005569683818008506115892843335297971270406864186182155175568347,5797086282011421572786423307914697914698477194968045171544378445276125,22068687843956943137421666868929503,4599945386497735098096794639884092704081652233337891954868806931199955635580424029319625699574226376882103860539657659360,308697109349905172318898092132516092841439641863124626323384168829515132926632005734918847923085157999099071971568049447789241314,371650791369730738566782840104213875469531740807738088444537060041946306904854717475657061154159243942333632499898434501705049059,204715715834702797636837746145348461540,30506001937269171051664865461281766,167499441442216961070835467190312412136,29856945022911246148011396324303849,281815158975263118242762285837320463340,250569781907624042811965614090527253486,354249402923353676049542225434547626992,287712548676626289481074857507139746411490609963050058153463533969349901000435874404679767935505598374153591238934384028736922611,1677031148742581776241253940384222216332276,287712548676626289481074857507139980067675186141607656272519007753029762130907406722581469326734931161634950100574704051173827575,3105562016171643453271090729945018226458453054115869420449660420361091513771231273326104368491891681067083468305313744445619990275064,37682752606189445923608942510416507604956480495491723776664478984975707609581592412842186256669871510725793939481793694639097,253903155390880393487114028083395929082,916125052338225489388394385417451475351442510736499463064584268418177241803841912091841372396434560754684,33103031854804450847416890883318781,45367528243376085886424957966297470942961684934951492950848521230040674932703711808060010828031561697079041779272690234926078,371650791369730738566782840104213875469531741111280102854807227373112229846029546638533129756056044137929321521602229065018876927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 92166015661861045291294637212013020104416478645803189944892622340599443891507918405442713263319464249818071124097979953035580391530539364154038002391830703307626638427152418152879856389157209197638258887494320451411811934915500448939054604900251904980485575644819909716577342214978797745689827802411704750049786445543552030734243665620212958743794129280730125105831732775661259608442315237708469942514995457417652325448630735275236742158956525997588957614565214955750221502651262509644607464169589392678914387922826799840950780873157379560316865320668675496087993466278929839720535088416442884555633003978534274598693725084039694851226162995228897854320991550663727751211971380308852474646218193457472515122484697155732584451893473557423071447420273181607114071471768054891181127200998878044374714329484400390012097831975098944767121903900516733960574705835743132573417972732835869287070764638655178255962809357318291000378062496165488848320240874319833919073403119475758194531721638588599969572533379025805589666452773782875084948865749913028622196501306532250579028267750930065715808691158534127842705961179772193206499373415535874810248518759501401440060898022312636855443505144946612789877372838410550311826193476055766689571189327848713175146173067109185459150599275617946581038001989106402193273002717221017843637503958017902092185533622099437174283024966416406586151969046069943469057933280101772856607630587788791494563805822880514177334736877243546802614299177469923981076188791325962950869571763639057155051937323144536510857698588791770899730083812973979051088539560904266876870403661144819601679601383170489875471377689608802987614537460762810133426999346624250662556112029899657429173557060518560046578372182810684813870250937911323448186310838158206057305412009578851368844243068264675869136408286685094420539635850228990391413512409081921360781962548737551675745010933730978823231969054869145838686971594144913165185204782179060761771555518975100015844055297170343396277614370202547062233627954333631459134843915478465152762399872767724496100686561824832268161637068748176641250025656643931139609132368453313718583957448470471155700519846224025969335251397880999039365785393239743045276781501056379094515472964152972348065789332885764763680126396685094210402622804843051607859104943844300180345564068427350280548475672495510339758803435890828068989989472076962084614698208196049172508198063425319067726576099471496976929458573600566010206141380845094766229987222917414791292770734335848603148891566478643450311795537596656061317835487634919138911930484052209155953094880725777118537992747288490145429821008330499807637050631370769451961059581281768769201267948082387892937836347213281435884390280737422976619291916118060413381583528666311798938392425995741453507161145199283319593415894808798129895309651104411691108961724378135004135527447697603172620905859912128711976074943379465157438607526025706250397707547234568086572096379271900565250162849490386755463541508276630472657193337939871165308718438691178497367016438380085023644885688309935244353297537571586325679802199141072787582865069665916129547210758568529124097993782106284911234321153571320036406541780284627006105693007144703239303806181256157008533078656517824894118586378550937332425112818622394805281552764448565323701491774342564828)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [45367528243375334297702983411158920346396713187375548353339562815340744837767859159130458046614427577833204563613568494314500,2248360270018290800717692249098,2562385144524194641235779707466899699186501438877933790433607040241302288123318918507087596253924015193762991398566601749,245263174269982397153456799217038074909,1292693544532162094243502795728075584480255635438955630491971062944111153919800670930340972671091750512492407734224481774886960574202923114931235,523346076869584996993462920721810290935773433865680115383020172243099834718709108216083216873915575875202325793580070,2562387610756998405078977912850758854197909159624871521445211085055909759961483933496703106678125034410744786863689671719,348932653486757012514218377358037034025,44542132607899221315465899057325098,33103031852386599208192030580417580,281815158995067740428888890052562920493,2562355592568443687354223757819518933110897403276458898831512565985904671992230649830508925143489277540375083422595523630,134831242885678234715287371766528832235170915525679,122688939056,2356941198758922563428965306092686173339142687768790349692523102595898956310882539473345016936889302405105316383629255692861711688754,11240697266397677963499835107559735097828090934,46824709755268583169041521335084171418296828068847232973999401787855217724,24578763327041873342778506529899276790196847612540917921224488070675238532955096389449347160881421174784487910926054516643671123135931455,1592496034482283723989679660303898511427812724248224832,115709617217,11539956792213503757860729892295547045476722778686934806210087122424695725567532116549148413498162395481268853361373097435864977249510471,710665791632066930637374132361197528081445545448122831644127640598782485728604586476162843754401933074526935248303939671280052447932461518198605602334286921,14986318976064587493421951569874908000622860598752410306758332430760586262430334816352924644516941,5457542364940117487319377364067993878263789396512180864924398836079223433406037674625153309745311450819811700956748424270,11539956785443712152943328237402284972939438657703513503702040152925449736093154986484229011187312218758976194564475391186362246520480850,353584464723875827563219733036420637784,180786690877116401986188172019386983514,281815159173340778526134768148231234654,233962301564946960096539601562290136159,312791155337426105033675624645755171523030400407740410047388186495471023740936569451120583713826042192676843686044896,426754503997075399563650273,249904843351555391124128105038241080546,2426632178413787801945086388260534456440472511620812184432649598772461,2901987845311006421903693513874058344998126,4599945386497735098096794706633687576610092308182320272667310512534471959225823090164675944018592807527121048757222876399,253903155390880393044806541060623803633,19797880099580583540143125543134452,6228353280430229548010373537948634637415781632477664276601541820458241,11413887133345747817189646327864119472383432083794082747921511178297624322633667253543185091162950437198869247888779004921467426845068417157103199491,1408686131366137378063310522958338663604059290202055394548925601832531076742326615209523839534969038355874686272751290348191132787974,30506011840787713996911619162809608,75733135028239260845071849481526830441774365934512454719022353,30587597048392841823832122020242711,2090764908123273898645012515576206921267783874041462622632108214071059711395277175067794364221157257876056870979356535890598684632423,35121160727127232602670268504071515275979459878642832379729021106918585888830027834712904706542718642310914065616869221574012,11539956785443712152929781542767671950870542677318957662324365315967955371564192001290191445170840124160938892064166167959878673509754240,171958756229932787313011013608689321724318137594100831331767807561837679834960969367466143373198611285459188896073504993746986375,20991059103942202592743452002837905929978963191761276004706947669555332722465016913227707162288666866329124323153986514429346,1921999223597090786603084438298378404013480,171958756240019700899379740231672125210537015317905899123302710014157440101186101280892460141373617601720940747689049585287800318,244606591710150961715009866580320757247]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 50374868570056166430034883165415755186160645295024995942593599327803772658456029800779912778927135894510889765641408282832226277785350062422772008716648286605581912279245426961571663616455205433466873130851910748953767939166729560523929371528197004768340121541705822126927081575896611109302322864960639021743893584891688464764463681058939650343514430605692838706348948455142507629804022486375137304923706364904023286795826167774940495554649738503583924755326078116742542930179128429527109970231736871751918100497266685688025184365204736002331088921033881021626585131959964887062454386459645177283062512487465016549121795028984049574474691283822662883477339630243687864367960812826219192567209335894198602073488225774945645923981922746205591651345861145128902367796815908663643407688151902627476895810945679492795205979631262610605811156866542207735994379217877846163963361081401257785366865248780867615146044744465650129741833567127486669151921514495018361399766512099420285733236273489601842720014001719229582607394120378702291668888948172304299402947860277202675525429902900290853857033010713011119663664261903377776511603927033381465611382183891277119853912923921429701234909739967786385948126912975405705529441168787107174012426957102128281374477631606459224964023895794061882931963360997430339206542681300258565189282158507236506243762250590141478763647560784363352303812133238171513884618926109340957868821188709036924676356341483067794407527729458718755551500891512627668376312530694263920961379271410716668548121177941024846188807906538669488936512183473954669604066712878541780392474480894878011819549491809906279768762322971230335690223413640438103236732437786960325777862150640975566441692466555402356755507737107577425059622643961977042852218669208843554538761050549864783467125214657559538175869506932078919223752326689135230433344758431338380749495042454032829228376610892104234135520749136306499867872752203242261754419904728179705056826564024950378221960873691655676091811175776048912686737699399230575136897766475805275056293518145433569927754742670745181631900769969797161204543874168890046865466292823363727444123746522528050155492259070512682533918681240291688735690199006016968373659165329453243581335972634447379381543275399966215116118254417475988703741834678877385221243917242611195664098370621170626714520033597524728092649686732509520891011356391995456760385897714011029576969198173696067435327267772413218931321163709327323944773306885504889465836569676525053609470073654046658522670372728174444397884086966246223332961950020286394308274374509171429627495025589841436164991090651489061710054481963164285736854729691430148697863309333439382524283924137087926385063186442160610629398071235018559938638257557477630678433270064475499662003284749905867751396837307474470471974795528994552398919502833757019949695746221444414744607834141189617550460548332562037444069041697651039362608636873575127352745380799325132645770550840556238515713548231307815226677095088287265)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1023778252741565632822899702773044171239086309555414784,16458891953818143569227199245740157480716052265,38182514079275647587098232184576601739498006630603915263612994148489329240810578106445876520238885823581014566786,38182514079275647219942857863341208452234631844072196649071014131114531841967806756874383228441655229380904986499,233962301555043439782094427577488287620,92084594566335669228081470124077961437034771916678,1408687486448241401975059249973372863462010380838404401777847051061307778130672677765557675405807616869507386968429455903323588765588,2562385145877010250961147246616480862783801201965869037882091378125846805409109819164598122422166045155358970992528566166,312791155502564727900530620862631770606033326492966997383554523219641673735534288876590565123496442887790505517754263,362235156759580766863855809095406331800,171958756229932787313249564345517585015776051269116530488541269332747026152632515293569213377195929718127874737733448800451798939,46362007394414442009022187040824897265117818937699339018190819811150262988451369721216489174792293647769244837069241752594333,4526201378212145744371182020512,94534917150665183549073970476219903401084827278208462132703123716213985273670048517696236653687731362803489294611909369739848590692207142817,426767639664309891006310315,366252112566879873594933654631914681235923665790444228776577556481116083487132939490510910470870873605983819061169472766063257517,4731075259511827709221661217043741485781967021184228810479727098851636576520070075667100558886332502109838461011570567091,4287251065323148511068148244423392289168993330367127836171385394010995531971212461760126012412078692598839689500348753847,339012710430939745815525326905720404473325031378707490877244745672,51971395084702129311809457563812704467382414434745403788753915287643816144450568064166696535296956621871778776301376382613683540096390065862424723040228,1408687486448271667643173461579575415977198322418048845269426637112138830622044377532656961703874489929197878310705032735195071096817,670513207203207269391122224130614904208704729506654196,2562387610757108499732873221429525438706956683200468244033955168464228228433666731177263553155599376434406115691582302201,5162946337351028531276163128625950354005297384338889496273975214410549959109458335488830169552140258440077223563008558660256717480385474294781802143067513399295]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 20217350738823599639986155712683219355791205934005880355300783015806275978642308988281553335977153520249014134297779451949174402946257405170539248743138579156388331133805256458475218592964766052202369416016062030954316426123120852950260467631834271299005366317063368572117810272809039502433510916964162371065097661438427657879349388750979139432299946654194026588710954068534205221029684083176934633840894572135044297262240006759326540833563432291985900938032919634344903332929575297221280172843365511451945055099850329585837202282322092863485973977882817773056143600427462920193570045208580415555643043625373447409395668392386392969930595880724339957816013559579010359084134964530797319700735095289809450934592024429121911051496394566873721824103592439978659436851448778360722320719522088958444230345113771691836259753957100674047276456394080633743461013320692512218061245807483678250450995730063023326229774574432741726198197525112360116022240273842022406703394040352410104078449055427096450240166688730117551517543761393832552378836551877926892851413949297687327114492366161249890603665125701485804993499272764955038148108700277289344277210792748814007147940651251531682445116421315108410095953699234556804055415397969231336929164041865190581906293282438481204072948818169713027299844977616605002420859954306270103853488966501675842196652981975168290492029120087788799648619446970177928222122250732578495709153762463181396783324907682031628109278426270240176099054295821242548063023575032964913965824646263947855454686150443893916527190941829716776577909193813312864119888118068525844874413610808725557328867225644942028801478684856100466820072651357058613562970602452309232606127365919060350124356024726590706602646754640792124785640611915186922129323513969554432140040842320403959037708120076298432139567634330460354224407261738813339722080131893368006878685136777308864723385065757521872886344662477100830366746699002829351780198605280076995321841733249445272615482224683341744092963297587805874861246834009406177375008428954545964663190075271590568745283252682394189868653835363911709746745382939407962495391469097024598722089665413868376802909428828605800494735799260479873680997191244973635755504039546919436130560321622352412841523888544658147422889209530264554114747027187476858143512350096619776318390302651680898432469938537241041298746133119738777155409996188261071328732348852616800420759036164494219060534809307675077799604661597494194531261021829568936690516544369857050695991069246077478098839829538135211845906347283006558622953045785589346053903044765783795144043804141640911285875994133560128759592978410107550916122122997212994549676254255856632667199194290740852161088388293651396573198231411309950819812809340795659803138645578306713473165482099854520672730709676341258601979241445757012)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2351395859536136583422674713750931461641791676627078073725797377430541065955882715873311822473106152796117409658733631192350800849143,20991079307321330934391308575471831311710163427869389743660346095536545779013781118158843907965274531446918251961707116210518,38182550829008197860029081875731821443933461065366262816286245684046551883755305629567566679518107370857345165695,37682752606188694334918329576889645527338984362741879577159005718684139313160070410108201621423850687830719046618292364093824,233962301564917944548577174166419581313,9024147946090807689510450378635171699385282889940545579395,3644777173820909651959187286404,11539956785443712152939633848272763414639526167233388753382639837153990407011753922039860114502197470790315658138190355056888073880185229,38182514079275647386849447566991281514964721677208404519609445177553132058275427373112777228303834258928318917111,3268295909090913988742438038008,330047521977629370054978041,111831671428006041185106736501153744549735831093324113192496487003856067513962132724508625773426485754,2416733410593332912086616517115,2297891170954313393351990290940,3763488853013203693685460871677,34400759436557670040780546606639614,11195665625187754118371030811754408379378936319]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 76492770376000311585855337253767747185892636411770771905177425786316071943659680388712241881310833361118531676914515921538288971266618781772501919887765370808430557873424694366130370318016923329582953658862761976383832306176805141680326248964765956444141522902573310443265130812083562474187552041876828682889989877751133252791290465975088716591457695115891333766089405219670760048168194806112033921736205123251008568339684752514020489231069687134595505337428727938216476217700848539357101242784350419401950471577732052137935096566926473532240582979202127263451625386684349150294804499309045898656004339833390312863905547529414844079992113145941085915541748703313869682150848465819238342745881984635023524171771985108589117632265772170671540363013465394645482353871655912953544944815348196957337637503339406198131642443471364869451812129100636938473872027015934876494898487895107131435549692881012684842128248008158834221966737072850416018390110159856748203312790017271483705652263602489243518091578668356779341528123855025480802335540032674400970592326848834658021893831288397961960995843454164120589154792324751945085580233047801682034763196010798100876383619454394001114044966257495551491511194677595869498278655252314533752268270810945581109641921304356345185970943836085794536751953150039474463193126663273279768341250513130282388569302709756402609413779420893743238029071827685849953062088608723891173662397062610513177247425101195591684386731642220263230195823840934756631956342227943609748321159651992168273082623368190812799673713622520322201894122327864657841162277461421059613444884207129013559510442691275801457023279393133856945958215385897411532523870846345880969113864580193452751755040579858207857290624261750108770399431978668627187688885908095704016137477278041768342329196900982135605104435651248655888496725844890121456887867394249443111427936094345249798554241883012709233289104699749384969948590992436413948678636299641185742183444301365437010371968218751505226240725334260010638520201121170514151477964886452770350647984048458646963477714925482686372553866284389737848121369569839419774690823981898513556006738931321612410142328717381968623954311530697228413832393224008700782239820669101749858025054660093246604607678905991137234216121875340824773882018581217809348679015740584994334106666218726853441983078195314047646656199799922414586163065188425894004454452178648108205272832358299649931987185152135458720955519444606774044043674019725861880724725177691090779838890468382626170520003276727303770038761828674824501851147620942728295107097137898777607058679212466707560120892627558984454917261017376857559759177683670726070370503497225310873001798974235320456596893639574573175930844764878152826822025908072550838669067728145630424410341682826520119103242348839720302476492134847506380609409963010808107056)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29856974723800044570442618154560001,3723869935167637605399876250114,4599945386497735098096794706609239165093989483773055521528594958410227666202915364354403935944207561016946868624530975235,4599945386497643351430460153424834751158594243149419933868281392641302663335902257580995349517321442083720523373223193092,5527941436435126125839422469964518003387053558340097326397291578952097501688498638149952771883482427991009881335242271237,23773307682602680281098817367513705334549096967,163707095507465858175025221530398815371165477120520,38674336561840300037092122583751916223083088307673851971646805468454763203445332782086554635386267647700341506695554031266313,1408686131861999970441983629430608770166338980205146915644332153200031137364071529629672410987363023836365171599167791031763448474122,9991414488785381249325662952131198711021709835,1547544265968238615454733195350015801673767667168815629,666203901970229185463791182137206283967745014747530691112646301635369828791997664140625635567754585620330083160009232,11539906878743308538705318661647937426890237704858932875249370246043922105087410372961105577770414137647957112962863717885412146594032148,13651327078614018691925063003518937928996170272279502325541431425871698933817434472588573340183061,70498515062210376698101479069050274576561307919143173179641900674697971112388957058008206719957187933856363293206,82523053097211947021747769926089425118889301507265206391704843976568349459523261688669117477460347975422542195223,171958756229932787313157824400877982155311618433237748957263385917772921865185460010920104477151672693577685731198175389432261144,13044982218795997301297977028477754730027927326568634984985,366252114281682272892870106248546790930581304446948398872279505666064021687253805023714147634481448989572871228754822074791471642,134832714892794891364724915893480248397088736520731,14604483842678171126063670352783902,2562385144524194654675888865616428452164609417514530869428236463020949804513527411838160285022181785391548318428870847008,2562385144524194654675888865616428452164609417514530869428236463020949804513527411838160041445093610233157593182932937250,4660951425692828029778180891521143609891922832528344317513551529677066875239480500140321923732215375702633004,287035627364585074915748105188505739979157946027292528037344426879844583316063910335429790266348075935757806038460898103594691118,312791155337426107220959703855843596770712805557852456689673660725442867703995506711812112820230523340917314943035952,215345564290260412367746223886708091441,107668061426243183287501905992086193476790557920085883714906681,8192297505023167309118019377639858735562075690264411384695935563716697367553122001392348952318946641497661606788676894132504196335318483962200959547,348930787247542048227791371861170956860,426761587546799704031472190,29937599234316129165530361137048127,2439378630490425228764321161000796336630337,13470597561009150869015588264451101484585691714,271844407573464186166708255270979119685,26936109643867417779956117622106696,8762912169371864912962428359256650,13045727514478734424337981042334009654467327545787353737807,8141604095638547892118309990171948469500227379693858662992,18824324424095979590810715439770193,25152079700957245532521807400741464,68694834369839616975963027173732162837230889071323173766787110574771673279816003096876956525942642502782731528796,1069699889406013868998261844576,200727545178449032575235703445299702369,366248146231060975088804754139438224114267178212527442037484909430227763904045645387176094585068870756028093204549090392729037411,128626952999588363535025632936630347485101756394086,93545606001108738016033248176678800953984494086760,1583419743359142987388688670030970116413065863226305134,8386791446458905734865920932373270029564791327996053138036,68704595529394644292580870727318811425021966155177008828623477,579284300198148244279009890291325492694439033891186931847733029496,37104328603945271096532700165293679750229824192241804747089786241578527214025460485492317521340399149292232178269301158029948,2439394581226325130151896299932371161393791,35121160697574525299723989154487859110750382236119606360817452528054360475869065309856254133456012470083289483962779493837444,1005714842192223882128054091477967897540058047489760579398844399375720523346280165511033678065050232924805,30506011840787713996916017747110534,2911754666534079754208972745351,37682752606189445923608941689963862229273159315541433108444173860507057538700212011434433734432446511188430804085454181345928,28559851264043388645261990043363978,3724022277234905742811974085259,33184131812888197010920208041978510,253903155380969618437501821376838478479,107070878884154955302089096654081878225874804441556537580006033,877157786054998457443349579475537218708819046928726010706394426002,37104328633497226810819722187788878567590336932156432132062184978649528798925040561583067071178594807461415442913741290711700,233962301564917944991317063940373490326,51905878037999426521309828124225318540037369363406141998583190417442482843,297762730957922875883280833118063307421,30505982130226771309888220427889310,1089019231019153335508809222588621315582623,1592496034794521374706001814838440868686768037797374624,850801587553406413176528842217687906439330390968364727867468262049,27098557114181479363932744042621603,4050850539965729350792231529124,250567915559458273633900463311363877546,10589745516807471870498112683802793992298531359124764952132169864888114276315543351910732979043486067375631533573783715601416577843843699411557395126,28559851265248772635991076624149176,311059148824475478297567515156626942649,233962301495612646489965377941788437179,233962301535236401514927777199328078524,233962301564954213651403263748223281853,20156086553015955624746799123500866219098360166990496077238138417030796258854398175935,4660951425692827997176156128677580283395839555263504144728148564156937258428890760984910159800480889097530167,546329209269126762632302446688593689638892361587204096438724307774,7185372117009398029274453119819309335642628121213823821926423788104512,107065778460608850265677198616495065101089477778196250826484546,204715715527662235232439632857025096515,16950243382032016258489582540312572082906770247,233962301555043439782094423179441777483,233962301564954213651403263748224854860,3723877189607836898926196861773,3044563282900834210340888706837288184381178798678580033861893461374304165695952315729193867117649668184584789725439361817069066758991,204715715834702797046487874998929107793,30506011840789780536624645155892051,289788985585893656755284062024847043412,45284896247276553222876554342476702123580853699708275376036461228322729862760193181331937954816785757562514599016648174316374,26611551490636024528170818059119447,26611719848063515574542745813035866,3248480404210452950499029429084,447606166437974528901801482594923707482724822594568421091072650080,134471621324560886053047330692977217708696526039906,244591987919674398055284643812219464547,568964070487984640500472304680918284522047343987172986191672450861843932597475606410742764058320312576943,21371373725824522494926580266962631133649178872356023410763487682337571782849751788466,244591987850332830451106925424691030963,38182532481019269939424386466835686151618915654206400552859641463898922659713764234589176940562805241115282877365,233962301555033768375573552548136004534,281811183622982011441178835392545434552,244591987919674398055266631612733238202,20991069220408646552825019359922747354998745550461788493191418581727510058232837507719469619716054247416947635728392457923554,13045727517036719101590237639160722680409099958580824583139,16414992837470811285772379234982570520812628964,30994037522091017821628415673838565,353584464723875827563219691251489123302,244591987919657472651088220818773552103,244591987919674398055284683396248677352,50624237664206009153021875310941862024115117794428275713944567,121319354978374359577964099074269142554329829452793,1687921514361104516017138574120820961127418,233962301555033768375591555938642799611,70713415551531770107624711797514899513152329590246059331103743]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 44037926130692807926045694539783423425255987020039596841636942686810934397355116044258039194302925472817284673321755715869645328526497832636883074590669052441865352456013871316594442667166158962218646985673391723243627636916167717277129685916859672128920135084751458651628218343294319499952989726925900952143456017303485546437070495366667385512384271656164316482425835630699537669432781761463818971584791650664587864636993671948043202185976018063718851923635856584846847548399708169981011290448267522917455682909771812293055256945700695170981260209877642906947596015316949675316311692996896887470323407338900182512207870407245109884979626479369325885067535744557273498177521943743858676004299017939054890458374707581175327752191483582459848159619460251791408135493083473850400014217389350123406449278090217305798976146774616643253974911993167587271468551090194679077997778778389586872995897894719927385784444007651601156505737936478427683800388860145914006003214982075692323902936941650623916913591017050323084453734676720841428666339605634964243592433467697036404902015204425706139287298292348958695809800706443035389871817985946146010792367303685428198620724689127020356497412530434896990108599507844497405906975987819625777016786433987958996361505818940474995378363212472679599421132832419400698614687960462787956748199887210267811162865305544345068171543491092484136659677547634482593523629413052005350362408298639127931611906773891911915473763380713987916240096824852492496292174107795979489320099002280879559198580830195521245239585583502245099294267520163795273041719436008178292465029914186782930330021204681236868111449308429097264651870090563843598969117882045997550182380211225972976591587162805787994853615745206871453024123343832728887747656911005669430688737772509744296883537351982605202253416808475404587450922182876195115681735969064585510242309409412364994632156206145991911332691755435878636286386638121041651725583791207048144693509867274823048268302944945101679116725322945465440865996045314604136188973445048187226113585674079209287434934566604967812378605540629558668479589025707774437288263423849086071496352597664274803421744306778457274691136727543469664395053685452666225092526352716071814324002771875275172469491073596347545461861116877901526760239436970655726100779317661952377258127898560633510507281465666908840933773162256252795470141051597805845578851313438489617028451700463443963241932611534436626020215953053664343936637767887011341137802222035442227258754917209058911545412494254321367197094060964220495217602174724416301682868823110122732195969700567544873636548664884558113504757500090428482786810115852699361123270555222384427332659369194479307579091074157262676836696933163500212792100975164405243095581604414820211511109174745132443187662251051580799317405707761757531138812488654072275482465870403007655274449997854152860185988943060493900147697715607289916762023281132241634895140173288771139049298106255717162905535365619630431771765683168779281365227791701253177178396301125505634613713131595449897843648013106768142020657139645297959207947995558241739949238434307224303349229556598541593870239291032969791487675573003867840477465875585484220679694969953227284691229974131604167377877135089056837024450485073453800528051585601969486698611053666063263421634876260777250)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8386791446459307148279494483589817672493698998503160785920,29856964820278106541585164924267521,10544838505994649958043657768028899714310120952152150256643,180786691055414826935007816193742941189,180786690857339584946068480707029904391,183035108204397295932291548351029052240400600334694112386536040458458251730563538610138261,22068687892321207279888501615799448,29856964820278696837386727805332635,297767842154857183824535631713420717213,568964071288992016604906118912035847986435936446996309602081401312703353852378145198268031163483342089374,180786691055417248476049887996368333983,2562355592568517052431358029181057821218520251722576972555080213758462593950777259143459912838391658787565535922785201312,737262781603288903140196611669498178685925898286137835864488684706,904032306555553959090758237076506007704358698726206628,282480259840117746647797676485285162149,45367528243375334297702983137085034905459857742057673062346874831048689269327893765397736439800309017075869321766820420627623,28559851256788653135966705682492584,20991059110099217201308730129718960571124830908788420369672988244044096309263796237731572573159619721315663872120092385979562,180786690887019920381739585985157639339,194755084692287407417797688561423658488594925235375,233962301564954213651421278145123626160,3268310416200443119517873319090,4575714141275981034693186759860,371663516727390691611418886898266525951615924957528018104448002466022862820180154054159777728121251899439939838076685829233814710,204715715884220399208252957143729351864,30506011840787566422932642013621434,2674044787859239593324167933116,26611640622318853075550610796063937,233962301564954213651331188545892691143,12283359695003922373087546697964693971963392960422878048601974188080539884730073310422714370075855,2896563935180319389331789792725976390642897,316820165094413291542449249238575481507277546896014831763784687289777901670100400451445494525736850657183296144217251005732072658,10544838505995675841324780566001187306464323239841277160660,281811264772426257750606972362654231766,993848156205877428237341806108847068824440280237321433,568963797081644042624953122219692584845338142766037960278949088171072374737684961581577071521303038635226,674797538627334732157899002149517989699937523218813685433777137182740196459573801371227666852446914995280981033856219,312758637222158616274326855381972138102572110916067232314560112934898789862633457378306061334802453766817944172143482777391705308,233962301564954216012694591572492168414,674797538627334732157231424709903599705575623468535287421986814649272184626068082741054839646269763432752272344460511,36030112684213072837534056348395449283549428477487749088762770908884240992663677518849665229682327740409666795516164736920800,30505962323187766345569868097268961,348932166708926524136348511668171517155,24989444016599512308080211212938468,61873882743110768079272929775055310440910392639517419519945957,2562387610756998405077064035091776282499863182753929443862793803037868479551996638071470729116521516214850677768452156646,233962301555033768375645616741122747624,21696115886713367581569410883856090192613504910596813965339885,236968727547448260767086522288694781277651896773849593785499102448,1595404420911704179633527630281171876694242875129572594,8239071324155046812598430091557118686616359085953889900542309013882131695753696980913249284338136532520119643,67492380610014564464686337041945923789884751836299474363383594107838916939451483355033511793482083463095533022678,552897581957239312094243144400084112348659499492554973410071565629254579957075927661378086022360153502714697875566079]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10032562299375621932075687689657842603836612965440554447185529233299578071583571318903439903558267319461679708218212682312317903466440792257913665441153311196578253166659327800011325594140282676388867770928558755001080449963761804534908472957518043812747929314195583262437068850114680009593902171875723450836964365643974864624757243353327067789254473487096345067623062141891186782446762122905157862243353753676885314958564498391000586050735951140730492934813859488462466730684126899833867118116956248599188746202351742082096575491268487075083392959464866511093371755341997481146600246399074487707796618767531740685924699496197251099786293355793951120523870214069037723998757435455848972752336572096433107580416349427308309014103318026524769770672019612250853940632774978182546038412036212640416483840361322675700344500005365870363397342809028603145127706498201459521146839061539024594505518833217443950719615072237364910910760843683074759890105068263848800281762261071062483996865466382581974514137606990273865133496218178597114609355952522761983248534824026228873935010754532872766588714640270402471540050669929172829364981739522757587223490745276965096340297726465441149788767479560528735949532841631764125149653108374364697375032468117984423668271886944934748017437345418952379584941662187070542397513256554136962923823325135821265699097300917194414466826711142609958007481011295938650719137267153788704724812118861554687495932854613915846418813368571820224367756661037447061298646202036167491255476410121014009455568283145542016544959666985387427760666199122580657938180864503533949820906199987573026752912449010268377253450843182421056194982093878903240465698556130647473717270184226584536270836386923296733422486269380806130287757351166233448364691881587742526911119046845032955681877146938922589821554002281773054872028270712261375271748173956649383824245754019612004258553517430611074066671753234146203408907779375316627585231042730868996178047557644191819085337165584448966761412739622736668885680266751828595418971698904351637731473838132307438064316869529886273440764901865685718056361316889602540748420611631618920613999466104109150614114419142338426720513479189984764372832146075379264553329311541929871808511994517252600007491897122138375547317207755074571289485847084654334800440667883671399478010620648101575291986025466922928115441570354833286967508635346953712841283887180323713364506718009798775053607355390505693952102399942964062480820273536043996713328410379304111719009779330368731131586434194918348385500821022876831520838494753348798255782274369905289425874778919898937677462527709708864959434457512427404367637733182592239956003064757790772065979714668088553180478315265534439955091251026209709420111535242256262493170867499514746605537488277376657837834733649183276589232765672509540466113813100216020277551988033040407113113479206779110475680576588927865985576889047758205463519424998012441949098896397586842464332242)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [134831242885678234066250264449675252565867868827172,1005714842826345033416588456748439261625498146700110689216801921482791985425143362318492643520066592288324,1592405421380714755518802917125769275776385130293177925,877076629774086410166747934271788569830662515753605264844727103144,1005714842826345033416588456748439261625498146700110689216801921482791986723217576952199550652690674593473,2009122805207763683062515743160093160615620,8238815987238698042398987482039878243733314650372087106820669677100713478616642634764180951560229307042344660,2009122807885328968551752281799727373201110,12678147107302329392187226403579911955768167593333637721820,281811183622982011441178769421579333350,4660951428426991653852909501033238200804767680360250029547594175819466349750366580538266264052354060667432679,2562385144524194670354375467201655802557251944272030545916953578764894674252844976693385316153657293874464371511562186472,1073195599497080955698353531770644267575672172651044977873221417227430754186124340816629040128718134313314096522903942883038200470848105561042667,346278497435313939672508409063586049772,2009122807885527038957004798872593566379759,1005714842826345033416588456748439261625498147905412314099012565747768404129808513279766665636704906489589,552897581516880856403339733412788790061170759644413761856312428690025323476181719106749611948604759542985276180770555,8238815992433418513748692637683214431236080817767306766064041340787031947261230504820652857792968038260256637,79971416674275907161694784052121030322518475506048242264607907040069439919040808720277954530307423022888515645326,552897581957239312094510224266982251195152697313445185731079826827569086466270093621435409985951963244613195974946771,920202685060403144392607332473808809155778170544509139648925064424306605617458160583492435313020101481208635391240694686789192087856904113461934875304112127]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 332740205450403176354633595878020436118652453837147686204140246220496984729050071612064539473446890535473124971806106902361342062715174912621113723885439133585387681855577696379826407214375591300197962846720283899572799501218896569076178385288402356418207426560961345267145646765324279768971035119209059485362495193264260481026573624971082466317023000271116180613290793333009547668118402714368986360688275225637626134583425607013774855085674423556665504241989409765309807288429410246488642532631640260442623911815999498333037283483816704727325190524021404434371939639552109235451550651579089432163970661248670200558617353534745407690909946324367812804253408819935786875745423840052256708875481806017530233766845989106944262933047234453462391933722981176488178350823804044812662797456615877333769407624190333430794038021454162502782634028524385834025607589027224524252973810505842612349961053881297981484728856410707456813123763653875771065804270319642278023451642540102445630800924683835074457855688875179504681239965534499258931168752543891947073917927896077830149327496384510721452701265177065187010809116898993495662435785853084071627384981873639826001587897063158584563772754962369720867306572741509676953869000197944481020450677974544826128094025988035624974479313031489987714450243122666310065071657430723996368397350011645472662632793151911269317432337368351579514061036218542800040893020703655481634949631503266756187200315041225685955088396904107855567796477585968134010860510539754401982132948940806882698293425854169021270675877256611483120243775226812671181954121191593548978637449298396281641907219567516335827961963612151025099486182780280091904453469816772772959740365857533922596532574381302080725485854833097423334989703024777062663047176215493808589900505397014998082374420790653595711384223340808411768187398707843527480142138142666761288015677989615342153801434496471781345285084667899779708663874939472740171737545977796541384609941545268868570262235409511682451249892060813583978855606389010220283703275107963318168019621335261048893766557641571434301507144670202923253594983637422472268202578772061474249175363531870722347443053967990346419883090124561347937359818145057566866018359921836458621597329896892657851112724989763281392447074455979958082015451857477469181947972872222588308856782809496426413033665078540202237920813748734087895869868041489200429054090740458998946680412800046456767496052473703376491253991410214598227415459414061031680495123302708976922261487250008259033375706581222071458486137542775908757918973293687954419663020426799752369124882836216208515669607894970224513696843198623092245066640001200118622916633282253581780684969581623074216936617579043947426046276008670197828945245506693430481182441501161990698060593303287797007143189347159821566926258076702)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1005714842826345033416588456748439261625498146700110689216801921482791984694877581383889677835973616054596,67492380610014564464629290087900892620685974059149777027596626665554332070507421273707254803067036514129312592288,8238815992433418513758640316609123244985348289130906604164576627021839376764298580677765620715105520002904544,4529336991393796191348389932390152259817170879071561330689674904803727355141834264343097921091060439269056546332324508159]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 317517741409199986132352672370300547587351008970163369930359380527779168632119993327806498369852305532115003218109209884660954950615512244940414424519115647520314056541923732031146042137776350719855895726064717026377273983691893107036744822199300157448554517523051497582624508564214939933410903250198625488561708498542581716662489936742676464585077406771122440399037218517517244371268431408468235637879805857326721640133663959524300139429384557628551749288085658973959430510926656130736831945968117259559169502420845054995368003741659057323560699244295586111833959042661509327717888427717437399402360634283770986208880650967436691102888801365757598192897443857194775100073019812694302489627093051053863265505732511763494044684268939948415011624335996388836802656600544027322425167606910824278920234748171333354837203986499505857263018309107419282806977877468167014973336082108764831539893959353908824851342774489878196110366989741519595651983191205328180911255463276433028913268885063307014005727137867327021563996076775441473054289778462751208104477082378691990457881166615044751775860731942732263264421228909036077050964192165048500051227930532060040162631609971302061100014886271526446193727097185139955642562135261830567806086678407765314705230609793551653076572979763321702768708032931989110053216934746845421326887554509120581827049718866004533865779352238913421965970082505142571662332724538215137359104607282498727776443785860009041021128128527626089431567064828519612301793583742974428331231642413733444262842113148281027733778090879145625057290357925068527757104961866027547697632523491561908982237834101724509340745026519321173121226672347220463975422475007251834017430383612689734803246563416636819067034322758015735293438326185882325029938943636923185089549136276609990867657567357414820797698085122861091485638743355201597284869646363773945646352981446162135845317688304817256917941034906707404862843091659624351998607799064581790837105958807687953068138316209238668816346939125190252705765659276657034913997657196592276946963764909951666824237208699379316393552961833980149478482940262179612001253606498009376449642882482503639322630253035254133486308220310771101722987303647355967291046144143238662243725864076926419155230605138227237875070519767859137695466370567091696918021077113999729477899414047715825219048984456503269741362777007838937140770993995365241451915275367793966973488618669568690705851994391806339054787270061823691319069452531274044750518536613088088561222751198546612218983371019953490011972976881930971020347187239596801818269302733144220411575797100080856484002784239062858905008635963405977445913084813317779905108425668268456725351666106721832724038721093503781)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1005714842826345033416588456748439261625498146700110689216801921482791984694788443654513516956173683766010,1005714842826345033416588456748439261625498146700110689216801921510015905953925546261995876620604453008307,1005746011249395362866019298285781089674848521234605700749793580796158654266719558837229651501890142319612,1390320759577367924212441642031264731768472562286801946316683824823487483494153707458520820803687225168159778779484978251400713950180759551718399]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12131709458033670405469851209662447479198944009528801091557066443708092485623055924163732562944343420004931054496307073298628631176167445663608317257883102165514220628814018295524519191473196392586089507061806292323875602380152770287731301838132093726747837915423747371525653575929585505674554613450860738762039758144311720400156216207426217405599369146993440183497636257167010258245006438307967306055442737492745957031088109080052422667047375485805212364991816057279461938278850002282474339753883846714968376969554162062175502609105773901129852936068587647142548873695285241004707716858418481496416468948407804482051704452936879026411557766058053728173091991623520933184785426444657082951104220171676750071348766998212019319951340966156595459260357777669733510967778523374194189036870771396540043170279155741143765684489074794374419174849291628049425811436225663685452696436049912014221924337869973493267466207193634811812495715498895005049736483802540349794596905969072733748736542119476781216749756443653371722284827214888019548509129362043795020005915562501822084219823255931243158832509269580268702962607106994276013317840137644536946683501472392195599769345462692870578509787129202732265984298404899308881293972667894717228943590426128922004045436662644531503357604978219337570225726241058305471704405274742042029953977107560570709238586985317490182006250920700709559641929629297016442188582677534773436324227323816295193471917442243954468641217399626397855819531256523721137930426055558933785398346886056622991382544917221065977681730258882991103168472686359870665400380146916982878417390486398533848107214634080137354615496822216621841470257161649889011957046384434250551657858727452690902894104789444833350988045054837409088398649176571489871333593322845675487531231725300768350282059520528731205343570160968038774188760891943650697780493442123939949327239140770311049757093509729826907595761459276100322833088041231829937660499266720183636330031729171511921829581292851020569091865723007246788317397004141275133366059601204600897167304572227704942767296807888319629896029700081765809634348235156463990444465070078999248176511284378451491299521337717019152222210157144672205990885235240745958368561993944866603273184100410048403027882502983851230287916181830970099993149446219837188534647974859495673257898267524584772881635340615401078799720524098981114969356703986910067944582068737614442478249558031721007739568173907987576102420019405731465418807828114821038973539395893148518023405682505986636573502572952604405327596632438130185790445493742583036504426265526409259532642215113016906970234068982957146382937324704491090104460798973763611447770390690059499560075963065890075143103775647423019161053654143242849161586983699824)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [30506001937267399876005604162712590,2836713455209229205919833761944804426298384,2052652364263082177601238731893233334465554,38182514079275647887520297974386609736940401596995560131996828341865486012048232194724578148015434727911361459219,2052652364263131703673407469817862817952789,3723874771756197669667310646294,1782773906576925186282236261399,1069691426925276478632840246296,3644649025912854795834472444953,29857420399139886651762124353090586,82372746414469571796618530534919177030181770186000816818642264465033797345295367159642229118235610748812842349595,3307929335227231365467203908637,8385599898662062619136111654768376877988200464913942097834844015101644077990338951723777519616226875070854174,204715716399246984997026656185748173855,30994037522090575153813840025564192,28559851264042208053661078337369121,200727545178449032575217684648743711778,3479275619725248328994404160306048305324995620,1287211731688800043706501192386340149510800085582361637,312787547920961554251874759421515847316713897252772501785852595644464200841776213930303434406196155080854476763018278,1287211731688925273599216377685689891085294655686063143,523346076869584996994197202932553001033756062051353672539167606341971134523977012826641644758585002648997249952101421,194385427414638031679541371719454257294722452239407,35957838158070603951602345933139628634022860435648894715671600,22068856289640741796490969813890097,8656052683305351138320022340064064946265499619441110004790,16458891953818143826721147187325968373443048503,1056647056067547746376955852058601678010925245440046136,2562385144524194643475524449603957221124100786147926715680503129443253754370038246329459023535495613232717754689663382586,30506011840789337598646878625051707,1547539513634769975327450011969782728191293735460516925,5578729391560596894774118236868340607763942797383101243206435257318812685206398868265646286865469064900854284584017310782,30506011848043778158188784126800959,244591987850332829565536994730944410688,33103002145452433817878504135177282,315254232085235109345185244914633355192198725906946112089940259416680279196276820174184892990923864940715397347390531,312791155337426099838421103559710511948271191382458299920073089087142971023380971507613194240278492991054167014487108,315254232085235109345185244914633780165843907204196988805397635126439525093003500706887652282100963071944402093061189,38483182627592176433738433217057613677659430744456858045232447314767535149283430173856683689622127018910286984262,522114764616317324754614755345456156741166817094582239749554396064233633720600508790590944461019579213246981772260423,291097155236839750183870436328155040406097352142834027908849733283592604516518144671730853073559007525023551460504409476681544776,4660951425692827997184113786157009938505090361892042771337308013103418422484414511697598328643179060383560777,4697654129344748099821585661033670691456109388595993715431178687617254749275698725159648569139656127104005194,4697654129344748099821586085992490865834343652228285833075939515643750791931218998993613199524968515743364171,38182514079275646952924112987060806748143047033690265022503107648216298288067186070259855813575976490927386637388,38483182627592176433738434212007635922336696410789027370358342900868815421859780455976331690248201344980648834125,38182514079275646952903741632650989067707078266041674947250912763367337330865389784838358214259349098798801597518,312791155337426099838320962870616585375860447950260712641528978060809897446502351125682468878688967861565657823949903,522114764616306125209917224189739820829214928778428936723444339293882548026231994349691558742574285919298680353043536,38182514079275646952924112987060806748143047033690265022503107648216298288067186070259855813575976490927386637393,434691563368055874457406085212722703883167174350249716137238191009182188465455392824258245849263134657210047000589394,464243068015351733866615344917470650892116116118641917044417825073600431323151344841437731675120998820190246085440596,157801685469491919271240118959746631813677440438328392575743715088371506689687327036643644902021012733413250345334800340178025605946209842261,258613030224755879417371301361915158181518800840088334604259126056304280511588888848883024599870800306482018105109288970335925334,38483182627592176433738431227339694393331233588226504053511580285415645935990310056010820761331359938609296815191,29856964834787577866380953269089368,1791413207889973436563660564514130788660328,523346076869584996994130453337681079707360955191564676855351208636841032147558811148188912257441072812380305188041836,166631436995644224129559528472750663546732093224047,402582038136814802204472434,6154933152896441813845312905890489557828874072328855729279,28559851256788653135949100611318916,180786691213871151963032048638804374671,4660951425692827997183616462920600151310768297141831308561163100886245685060349581496933739121497807704405136,38182514119591873565866959703170567466270467946126544341096835422367636905432673235641111323379903450029557396625,5120268714971372010766963160303,826535263452120696571993074302963719375766506921338726424802793405688636055249040346449170841494043604296,1922010520655514317940745961476522332239181,69453588510942876296872773207780748879318441753048046706815150049434778473267354838558866380966442443,312791155337426106947753656861355970992050785924362321345998518720692836616764950144540486675617800129754885278250445,348265605361961126402360251552511636943,5070913132336810622118587708880,50420795537767183296556983859953341125487896017350971195930065,50420795537767183296556983859953341125487895981322174176966098,38182514079275647887544742406102623569975622945256472669929445962589477247055865880116830723612594768385562228179,38182514079275647887438806588625579557904070269111204028268541061352300448838697115361206178193079896062300370388,4716002118272668671928398007316395997059067523753601364827437705390865123218435598183099405545326299760932309,568963797081644055555600102485673497019141527321732742754139309756994545629904837354941356882821453559254,38182514119596248167485742774484560307206742979939773522979150236483156147025964727940823626630699023865449919959,4660951427880178972670088138284480177627562103874438410442505088125140174561911495954044652197152047665100248,568963797615653039238301812049879745012571252975479382655945251847997351630475779553697559471465953342937,2562385144524194654676162271957026328655230089040277875517216247559959606487446793217493402950436601815703782695008056794,655096535529137492551091904659831610655585073225324725705062598807996308232820891685460718456715181094298379775751643,5215247115260539538803393368988789077479046721063272837770950358426524524302592673279973775213288275298975740935943599580,5255594769605647485516767106051336138015448374076229455158929410872472143396605816946061983858290428915161727998017779165,5406898473399802285691918620035887615026954572874816770363850857544775714999155105693892766277048504975859179480795952606,5366550819054694338978544882973340554490552919861860152975871805098828095905141962027804557632046351359673192418721773023,5295942423950755432230140843113883198551850027089186072546908463318419762490618960612150192503292582531347715060091958752,661253098997324129928010504675479050312628782486334951746929372490930314204103589295221076979335259697224979497203169,646477346673676200223405864637925195135723880259910409246448762464338168539792135315940727133753416331922494000838114,656327848222774820026475624662961098586993815077526770913435835815399598982666437968794293697474645242124150998414819,641552095899126890321870984625407243410088912851102228412955225788807453318354983989513943851892801876821665502049764,27437151699069943599534438454521312866876196612460378151287807933343502493294981505890954588296421807706195539101297552766437,79967838809709166571178211018045850910105599758950772180793756305602720205643494948958744527417505065128735913446,2562385144524194609871697138331673797698102383657290749195293907370383825577799062549121564039708145072107395686617691623,1508504272357902778131440728954543024153203854470367149840237096902178880809418777288597636712409153330102088636577414799604280571368,50420795537767183296556983859953311414926953168224373616948713,94535325958626159689721624627007633986045371752437691634826977858304911640345844900441302135791160861954312148908698576633031145752461686250,50420795537767183296556983859953341131533558187135440332699115,655096535529137492551091904659831610655585073225324725705062476208353039184719675003004777847337674321652220147381740,655096535529137492551091904659831610655585073225324725705062476208354135177143201989009691761747901898026793060906477,656327848222774820026475624662961098586993815077526770913435835815399599384183300705446312166310442438035533975369198,293126445007444365302409511767136830543763977117196071343635289941560841582063,568963797348654659748188051750502031741377238650141317361363655604617150652698313831117490718595692475888,5124464892984303537271004506788993515143043953536799586844928540915168057778338168520315012129210304630263214849296283121,5527941436435419700382597050981213760514045825473635686599586211796102508275746223828258786460977871141188429855775110642,38674336559374067233341719768077631402801349495485847364837642905938399586023410024053311486362534188056149666749826520430067,360143129065030090956081067469353826896991105183812471793077030169704693814242659529302423736891056492087660060360705132999063028,646477346673676200223405864637925195135723880259910409246448787026176114201243871825099430294765311652516725130376693,20991059103942202611104881587129826700892931413723304157952740042943669531081543315500106619464950723450056217014314280793590,5366550819054694338978544882973340554490552919861860152975872407700594693026450677876181014876998899683840284064758216183,157799504936670152450386814359137446630141792585605134749606850752361252746152214561461689317636282200417330154231705276599990629276863018488,2950292513300726505112216104708946549940151133665791768928886478916150003735296479334180344789252940137212252305605851674016200373753,360820050377071305521407828744779384441775391579167895761624443132907003894286574887459865153656073295584837075342126969759315450,20991059103942202244068942957213071750742854726920525817407842752061248432063359024990621231963302396620839817376445868652027,829308994003693972708246662590349277754163911527084841507701659721924890057014196665737880343709174275739526105915654848708152866023318495540732,86751195267582573556959440668431172110432155570153889963570131783337172538063022146380823977975145772153473811118005587076071277688581643140305583715837,5376637732640971325656888317238977319624653333115099307322866366999753514866092690047734419862043689834554226612658877950,1073202298179179414994286892771404388891070657613717764844985268055000596246906661281936945483941668285615543878574104361819952653149580069811711]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1580521874733040742805868161228377209422418820152223676097645013872989454784035157271131361913290533301310583850791157901048646599539397820886753559906366443764990255536940717088308210670480826009683915620796236479530930697366247992042737622921438335916894617900129965122727819044152405591228631377906276117856124934888090210377098229381367937982493906307599195654266466874460328344675371539538982698933501948982017888560553577122338671661618826040255025987470390817862567529657030962584306056026379943521254831573970793700872536469270340712778548087976735362618440069722169236506639370180731132524493467124852424078093943971702782992404330648856796014889032722114806877206464022834177525643175532080316215225885807752445708307243274365262622819516733821984020114638981108588154192862647425274278236977385334623753117576188031754943211973209844421887535277323554711739744678797568928146241488819260330993674202617477511307637920557294506879456916124586186066224348609551866875802871641237996302274640968175374871268616862664336663055663877068315610920954847295948602094888574358207295991454002385170143849028677511976758346798530215177608127741281278080680129775687590693809031543316570518177002573286743799696796632384807502175944211259224791543469954225497386320641052219103106604080927512634872752319126131102980013329155852738659263621063715339272306215709333166829839261739689828795480150683503788650413069393482505708866240493215046336596487415106268441535278050044939990628112581220870363342195791332790263928288231927389474186666763110620779604504954371371056851792837460647793149251664205710840542073482726994287022472690756129298753579876792625352325169867621474799596942347687923682909444467098072390203800694933661527668798288173670866967909748499834790943171213144275222531075871350477638291457001990743594756009482398685550987992575588007679931364593508984613939422846530853471723519098141701167983071752352646613946371924265797660430968088479992349117596680491342523400900913292336590284143509460250291308084013239908411607861655713950334471537455920908452602488835929161195835526435400828576081033976075895098381222160092374410220962620101343009685798074147719321535260368563721676222330790731314545930875272001339314126729598175754950679743085831048394965674453848422414348535829048667638173288529452184330995853488031000565887776193643326627460992093635662281501672804632127502926068060419552592519723363741735016073889540736579584000712653603289902701228795831130435062322679364854311485564313612029960170993886163608481688054240821874554665411084501284997519398469139596822933442666586344313844283629148749053457616426964727439451926215497875311711669817089913796519259221889306605598646911916015781639398132332864534248784576484329916067474369039476238114197694279250697253395792713523421164797538190746762263235911250349889879072490698312987329249045128377571632951674629906980193396487524827700081944903884255759466148654278235287954536532569812136678201757489133425454220600615680959378565139490682126176519274054334812103394677661993621143907350733185042589904992918924428495537993025707163800584756933971200372075709935642153564882006528389114517377580546671097847107684024269473968137852057274673411113554121577802630559244721792218948853906772550980421584896291433560307789087949410989363414874968)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20991059103942202244068942957213071750742854726920525817407842752061395551635647748770480104322953465946295722132540001203712,2950292513300726505112216104708946549940151133665852506976353512614794115854730525902132265243921255486792874773657176186869946365441,12357666999155939558452762451595616453863045975821247691491222297822649375134106112261940143616426318775915215272742897633409910605723139,11539956782058857384006610233872119302457251147679221490336274714698635586184504545111569542305524333905048005677565417641978413900215812,75296775837781183853003807672170702654105406775930750590516038504094860184396453959684387219937983540675555182000211020699456927156337386289639333148167,11539956782058857383999221756226517820562179168998741654641965070593861284221904895073401139622944439827060770906779183960181121526904328,646477346673676200223405864637925195135723880259910409246448787026174287547204660181757907104081599025225770274502153,2562385144524194654675888865616428452164609417514530990754579286970725559732920853189748331497636233109922663325820368394,6110449276794632150973850846842877750176868507819141883235558897835967509609593028528796628157024054626334219,171958756179494520783412780705489483782085465922932947496315664500876634146976464244117371996932827053702856916337723159613650444,536890516939954054914922361795534078727288119804725389043713864255954022579399964555859108434043454897490841248577038,30506001937269170763403694930834959,2734773059584423283930119619851490361580888685433888861761278672054115789179041297,4660951425692827997175658562503802018360333720297222951913307604773524814033042364116992234861884264492938770,538812179050728020780813718901583553782514171460564501,1219686991570862150468904776200124986570263,312791155337426099838354337664571404786169800479037410131248600797225159058516237277290279779882363253711283473724952,1547524900670038001973731549825410442418027230427985558,611519768203051492358478615368393068676088539186812371074403839713164616097435035931458204704263739913919,611519768203051492358478615368393068676088539186812371074403839713164615367080117267479096154769340872514,611519768203051492358478615368393068676088539186812371074403839713164615367159351476540955977971570685889,5009569941119397825400657302794754514852275544620815306320452427246567592251841359050270138266355364639389659,5009569941119397825400656817097881446569677536464690455091938619240152659847256391395895361170388778355898361,476403484281213957395977066452572536501534312409208695565722585989166443257408252357585764769684734049004286155026477547585770291623246378356728158804839750102962780159]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 51121462653824837486425466172522215730463712123947604370871348616078012863441868038463676904162025044916108710542001907890107433793961971162990597241299137857315733909854178383599292502036348487429047544434974381016550197611341370859715019183532137326529239935337860400191824288693946793681977325234318226694387503917837036522795308588826723556504420127585014409959802810982571210920207920200991683369838667582112473099409607780503171891931945334289370244275288977458566006774929749949518896763796636034209603349037934581297516168593731594718705305256499003300663025983433623937799802517189184006755741294142826612025994851747147934640275391329709283397188109991962565495365899055862486774486429692152005363238161446835586561481257371711639953261852626808675768124320146194321126762714578284559871211508805461699499760074406958294222139685496307706255934546556230486131298880696208177422431010141152243692608377000457585041864275736447091291422803961476251775652334234713742223420588806184451987974720489081436260508352722939153648061216162258760045277767652401540156592370454109366482240636923227468831599535214611662682579949852459498610141480592811287624806990275627926794451625415969386225566418266023768025908365233290365621836676485015026592864673306107654817371965634686276212997161421419399416834462938541424960876104719170218431442680913318937813865697465992876199720067245373293241838738830503264363243929144351048456197652252008378220946949261351436388549700168453338562418298944782703310040493057237362371835775370640632559140036796934738831559846958330627680236089883477010387354663225095524915708599540444708030609221877901704283740091891957976279183544998403276152340499292029643326139917387124494092890542835152743325386100891375072111607668224736237119542412702292177135671262473490599421903798973925084251373752349262271794644764989366310274965941036330264423209542418379736895839052117041952233345166016241215440075651023497923954798506921918069500711300903403791816753178893224349893992874003848481762785335879589980421858997277171212670234002698046771836121732807026082038680159594091186057364514460390927191443002706122846057593596144178659905765464476269409512021524360895473612207971351181499141468841031333067695058883039333073341487048422973221145083502862619152540507976552699138071160909730275313435700840465729912742553555273942513456122410902984087298877814668426887729091614986398481620212597204245505645321306682175373307576678547788300966245144849238885496348298281589951852833131418717868347308208072891175869896934064140950035104969464176064460201505427778326272847344852211435658768799630325362655193647306913378640352041997389719072056141611926436606461194944143386997195015186172236193173260883686969894692653263288157789642934549119652079925689718823074476348866971878810011873524675552076286606273948968799855038557508128230938689825712091058333470866)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [233962301564954213651421260540050716715,568963797081644049090398029158447148999172301413061818454322888430971833513905362743873999489158204209517,312791155337426099837853654581503149133069138630040374657628577233276435606087538719663198194137964922254448406935918,312791155337426099837853654581503149133069138630040374657628577233276435606087538719663148665655913502516004664752495,38182514079275646952862994944031146134407853836674850422073800931796439893319238506144032842993546851595034147184,312791155337426099837853654581503149133069138630040374657628577233276435606087538719663198194137964922258847527188849,38182514079275646952862994944031146134407853836674850422073800931796306088850041570126281239073975177678302591346,453161253772615786588161824146595589904551409464202798087581183266877983796868172774545171953968793148719204797626739,171958756179494520783412780705489483782085465922932947496205047824889363158438354851559791757222845121269873573871724642338716020,3046560694210987402959555035267985260369147048510291142840413950243620012697194233705622990472171526988055227718556563829,204451227295550740930925976362314426392117679074478530905281913490604071888678876708152598316778042635316246373862978230964828534,4660951425692827997175658562503802018360333720297222951913305777807166270611333901660789017173328973172685175,312791155337426099837853654581503149133078185328777729365942823363558699911553838455733784722994295465668026663287160,4660951425692827997175658562503802018360333720297222951913305777807095479250942609557386914659887453250369913,312791155337426099837853654581503149133069138630040374657628577233273877978222209639556341745680711426974449645238650,94535326008536247509898426539477789692529881701879560738092321435521933013953821281571717469119436410497526792020642104784326212367711058299,131005322204233515099745333174563955717171222767684284899193022337500012853354144521163341303538955070405138475570404157868590676940052085116,1408686130622419114257717499539369851142844136840666705888911751781477206341415716692281482445704242952347966217872763321682919274877,312791155337426099837853654581503149133069138630040374657628577233276070632178733847664345164829728722893226155030910,312791155337426099837853654581503149133069138630040374657628577233276435606087538719663198194137964922254448138500479,3046560694210987402959555035267985260369147048510291142840413950243620012696525118781564263341682346671708445020715596160,568963797081644042623981758118139894819376674840969598622229709204967709869499830268235707355941413435777,38182514079275646952862994944031146134407853836674850422073800931796306088850041570126287283998221156005139560834,312791155337426099837853654581503149133069138630040374657628577233276435606087538719663148674118541867818593212807555,312791155337426099837853654584487210035041626567562583483500052184058478013089187701771212654030147023272353791588740,312791155337426099837853654581503149133069138630040374657628577233275339479859540542474495902031376290251262715345285,360820050377071305521407828744779384441775391579167895761624443113160547055082245767915640275028353960060621616428558118474070408,25152079700957245532519607839701385,407602684108034669998964184030804536442427960932713638822012233701098480300090295984241737963513615259532311809603978,2297891170954205177217217214859,20991059103942202244068942957213071750742854726920525817407857562004611895067884552214710402638416523308084583101448463694221,38178544582783034213174665783605019524653997521220334329221863965892489266897545129748498479647835016544424282282680582781326,312791155337426099837853654581503149133069138630040374657628577233276435606087538719663198194137964922245651508607375,75731418342889382409774835537695363255948435803938516237400464,5164812547329539949024375922312210947274392275311090746414383163770995841398131197690168238762996590672604160311204886929,38182514079275647219967312241764843378080601939741644551914090730014169501492394209862715039762983498255209445778,29857420399141067405472844320520596,312791155337426099837853654581503149133074566825989063234835836770277178414433423768712983455368062416167780451727765,233962301555014424234258105368425576855,63885019202873956626672539276993515948870924789437207579934338714177623547427516157317302548811835639337259743642,50420795537767183296551539342082576399511538724083927521409435,7798464254609042355747020648679897619536978662847737438894198794461619406588802650151939087460085864926919068,1219656418840022780357387347734582108731805,3644641772358009209633389459871,2384782981991343203709094491541811022263852032794625038540223382417179503807150807501149331243430518965204930493287638882362444593574,8791618351080087189070755998646500763525666053430228270241273312881163228898450606464555835012327420677387815212013278089500172361774038357620406703,2562385144524194625555378860959171289569549590307016246375610642106182529182358471298655647774997560480120331622015941050,55317535860915013011250222674145013936742948276091202852924525345328980176217476070164935169867113322059432835519,2562385144524194625555378593944491533059222123945465986468672670167710873485401376178037590423587278587931209635928848854,2562385145275783349765577312749139164590971058134035622699257280602497947625911822097738121435540385143967055354657880543,29856964820279139865432096084900320,312791155337426101752365551018614689094143325676936764280244485219778730227713491836004663341072614712004910826764772,2562385146628543877446859768146321844229095710974288100559951647336153972158127287914287572638938651970182147727264168422,2562385146478237152145779925461147795547113311012482402843050774991663680891606790200346255903586660493436576223480363510,1531972414005589652047384594600285951653968291981756967489128196730014628017396737441336146431]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 456742544867368729113770226419344078883489908861345445220305124023772555191160434790867168512295632448382057784581566492418988792966599022264698292371429731483162692066901997792339870488281295360256632037882639843668568065180736807645525819688612238259936308906662376375768703242143316879438953378519119885744911637653244465399809149153195838577627078271665359661066282825356170131343076279032377431080660864910327487697138342825352096796785425828645055046174356409431120632987062241247547026870236011310494255876393309332275891524016908564702349339436030592972955475849878294047290128637392401114632622859781937838746007068978962686416100759840366601619401887989957533053360344896291066360560950361600784326164064589315207855650249133192331649505604794065043593394571302778751301024308538547247162264102197729263812330518109619019056186149575615824510882713687183566432731096252971066323626914861589836724163464493373240011920203832053911171504158612551198964029920323660284247938723057812364283670768037019840198777939408786087455627006757972394525683285394242741075077242512484686737086535082530022498686591377225125720517699002513979923058231117901239092214241369421949097593412178133525633489061460424625487296114510929944013107429999187020949582441929194244955460102065455440075742330549895687141950939513323445180441614705830075578697391814432671955520484303317501845662696653367018440927696103511637089799186598322921875644466392590102473400882860015802217427110077831932349281387504376568939160330589258406593899925784843935802025535080325153507439082572917275383488732328432545718737016735494374682752095213576350063900048828397550231644067316371402127623977635380417299135481639220664353277105671036579236467364984545884723807330379648404554879596759808806716604480578889025438952406252389368433746333040907339050075384726646424486837390548225003276089756393203495501220317573091789286899034223236560848199233830448795336122012494354573328367489156431982371000551813752644964827051808869823027348378858029005857571999648099450317395839497585549137437417604507363025341696886688389084183842708637716295495320692221701147140870333030598170669677045438889665582242195236432818419651514831251966491570705560430760964338059551426948661701814931777230019581362636652590717553194289481257296066113106849187309419493689701703859677281180751735659966007606495436755379093338096654398068989424088051245011867578464573554524396870168097002316314373103560985235039783563531196324689433226009073611268377839446334656746662183560024423842182291654601173426238832889042601474772496455755852078536673448351265176097888801664831177168198574360227898116078410689363326841030457377869106055521427445268892036442076303642641089910119592399515332951191994005642015939235137565689465646165107215676781945425626793041863936506136991643760284657629103926841357769058858718806569267825494613874922777900532729382978841373117740103831880462730243090424005053)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [29856964829951874696118778789935713,2965865385520771509532807527751790452574654565590941418391117983427949058329936989191397951993905606776542964769861253972,568963797081644046106458610699727296066878812532136777851585983646885528384343670897276927239223920147417,38182514079275647820729962382331479940370604365428868987416756732458579790649344525280324141377228670592216054746,29856964829951874227634466380626907,34401264537855543892709534736858078,2562385145877010250961146846106679464804625010630385656046051987790624488575004437988175448049873895079249608667207678943,38182514079275646952862994944031146134407853836674850422073800931795726182360599594443257053384922601495254383584,2562385144524194609873611116272086680719118875882922634211673848237900559123189902986784267344858549746245266198004612095]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 190760648312880047227363426768230573666985973428986306279685483356671630987577248705718092896209010921811862758617319403507429474179312753738192686868279168995401134009791607287228808844226684087325523555707853594371439550810488750515807715469256088171140020850418238157807036854277370896588986185296515544529130439175967356710453661702762082802541320137204360572063983374074348264072508996861192061417727280239965563846797271904071493966603628040749280107861994064524723740025355727843560314041617567856625937538062544761290103071259944582413891470617219701472030977634000406262651342367306741029900514931496513688208294681630877169209753398321981632408520862193501972859300460545484708851797995803470342374308465912219148128561631470176573023831308063172740753442582519144452399057397944807668889699159067281507512712216161371257178542685728089719143835418677941449884193940382327641590083306415940800100259833831389528346156870579954086444142397301638317623430588155555765122595479292044660122135277784175117716144616994378356232260902251076462344140188230400218894533667091022981515055959388076724710149288025761689985893185801299822581280881256492301102036044204103378306467514174452618574793785277104793757520098455291111880172683208234345227810026223339468705129320241640931585040577741748629192137846434556671632133600811908926395242098004128246937164277369652945046552790571029573897790487509182691943259396978665964572605208692333253970608925080882828246201570361713839330304098476998821310621413257165536847752687665677941921696993246610506634473410784285584775070995456419467936557868861554786340973668235078856153007059188021157616297635623086747699199025999444909476141522951191141013605649282081736278827968249626811060860249279529046861907526424881120237956794352504908305170638256980194821610704426651143912019845470387059234395842403033611954791270435657439459962589592565513389071335788997379163556865609556764979436597689734940972919561406794171948381144522301356128290256964587776455683597408127025643409477101952065025280715145952147111852271671963024308479625341406025562537034738103452564827160754024660101436777877480560360320730306269029243068789212714436178737178758660409045888543256276992960782088251520345239294439980095552143884963649057538193584768520247024667108051568813779917140335392779602549203177496042286613075215063984952001495890022081287634080539711990590506779254423798517336274763166937899201610184709509210486598289472337553263897518486607992386298902024448612103167396859253452247495406489518169953095154056408823565301110549258221326744659041557433808280074830059519106835347359726235134074684566603955651658945125520060137183881560464395533744791849534990758665576837710738126424184642427129518849178459155511766993226595343193043662567196236534258748)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1292750854357322773847410873707158260383400413648620341576158713955474623362000854967609899529186038584757707670065449912560591923135342245428234,4660951425692827997175658562548267990872884192579427115373314204574502674262624873076618819302241444919622748,136964037370040206893734040991650229496244539290773144158849327061362986542446551071419500610086316950864904610011353190647827497207715708013,568963797081644042624406746593754098544142044104743842592569450287086573971431334293079168212923318385831,94535326008536247509898409298093870840682034612216013663018524543454910087526016949982916988111790157130478166698668993582355021014147120297,312791155337426099838154044061679984582545409779801243655722400673670607855064871869579082201752095611956086515547309,81850514996681935986320420443619359050901200420014,5527941436435126125832040098238211537510960637901049457491725302832183488193800024395847299754855625763330584740293098672,312791155502564727900297046169441353093437441436551224446095717647750362821291346468105794346140379647712692441038002,171958756209760191904382753605615037508895786214178223516190267143934188696098292505659604992173243254062667062357729250082143426,38182514079275646952862994944031146134407853836674850422073800931796439893321232753865136498307857046173370137797,94535325958626159689721624627007633986045371752437691634826977858304911640357366646267681948357003093808088627486465369707248561329960762569,171958756179494520783412780705489483782085465922932947496205209596089706185727007564778517995159981175501465855438530691389832396,568963797081644042623981758118139894819386548671880633691827527891795722203135480591254677271825501764813,568963797081644042623981758118139894819376674840969598622230199832273048142995561514603737636193670642901,1802583365057166528735990627543,379282492154376138065138652479320125580941131904664431435289706172506368956130221233372800162840323888826570437147864,65538393181146735219106733617133209216143405303868664768912271558136298701108200501515746643674712806271741967578,568963797081644042623981758118139894819376674840969598622229709204976351393004908504015040101177805094107,36030112684215628106932718255006576577862342568298151599966290218512432993895748193605841130002581524973069831610041444187357,536890516939992131396125529028563104544214472973045196626544183896518264473544510601508864681439777974430669404749022,3107082175728649323029615841110590468759069752563011022317893272916090412274678740680959013945888295605822788142486371551,4398207114772415540397060333863107492111265069443118422701952293799147324737059664313402407829266134609762552240628940001,25453217183569095254258612970377957120074299412996186294828181692331557708943139704163379079252415332344238870432032562986210,28559851264042208053658880926203107,2562385144524194609873611116272086680719118871359352369203073664112300390146848569757750071998360073108676266835883179236,171958756179494520783412780705489483782085465922932947496205047824887354289723598229038266900110381219769038844955171303916158181,1547544267395486308160693393359642177351295310600715494,1408686130622419114257717499539369851142844136840666705888911751781477207546619249886889787551628960102115752531717696437730238643434,94535325958626159689721624627007633986045371785828786851478830092335495848464380587628025577884508217184713639187990224447369241475212754155,25453217183569095254258612970377957120074299450061415426598218533915887537066745325160284092643364137140256119206474298801388,4660951425692828094974274459623421329540602874042015439690853961213520898414986937730624292786687060826242286,4660951425692828094973279813150601756256292109545721798010653048911926202980106009776837973792661994075176175,38182514079275647486941237353454924285639832564793928770245619417269360754390870022628509651893695020838970047729,38182514097194426144048176877583758060364398492910299357166828775435649914449708838207227547008000404750369668339,38182514092714936659749608448959855281443785508062360495553309949558441572100730991581700554182565001108547288308,38182514092714936659676274159165340962764837152515126588113776886474166272382395054476989041072090854619193916661,4660951427333499802888782688260469760526243401240311792258168026105462953078080405292327923504327629119536374,4660951427333433053293910159820394916097925602736730457741844380706402108027835960925897278487139411554319607,38182514079275647153193262990812723911417691029727887019621688149706032781983157782489848531889444576076440386808,38182514079275647753964073212499507329063503263478483631498487589651675289664564239466041095558056918786689318137,38182514083755957691022094324272937450906576519304007187684619861896856083545039502338267935941954309305900580090,2562385144524194654676162004877163409952236986789684717974591032699706500624606804740719548008315741655586417410031336699,2562118756123923395601550853949859227873728194496096935218528373723105258472397922288777605720002946314020271252578515496010478894332,4277164151736871524389804075794051405299543943074647291733794781618293108127905219932205289201984316930873297774382791933,37682752606189445923608942509782353851145131297444538151283904282823002932274057227904001364102001961072722350745070703066367,63734712477577798431959809001523750007317230153226227184374956605518321778122113191374824199049530049426157059328,33716416793447202741202352770180593657275758687259979182688287374712471512916107186058343666653584467730581384391060950727937,5659071313056726952650778550529656596036855004604558437246830444313764185392904074935660322120051598194455084451886120194,38178544582783034213174665783271234873697073634537776094460874032569018481051332869188396031628702238012431389995369668656388,33716416793447202741206832259765114400715032279975471938852551025496737540137969851535771944743428103371552627384629443280133,522114764616317324754614755345953358531125350354659561402502986388178836660357096567140533025557249724516560468557062,2562385145877010250961147246604248699975265459696955468477260140770483149112845998488440004471728425757718463893662186759,38182514079275647620456733333030145882802098063772445705480590140798391373105230554040633699545386475249018715400,522114764616306125209650189138628536381771459828410560744028188026824896366878939666136632310761036137311715171876105,4599945386497735098096794639839273932802204548065942746839414773668804001107348192549401116570496663571916706496573979915,4277164151736871524389804075794050907976307533288005136354837643912095419756064360949602549747972895502643444967704476941,4599945386497735098096794639827041770236532072765070774834723757424968861656447568025084126950029323936882494873742195983,4599945386497643351430460153367783817313474082576598753834198218866315889411925796286453776893124389138499157707307728145,45367528243375334297687304924156813104384544480384065360028349802404787563055554322253890573444002697048874757150437380570386,4277164151736871524389804075794054886562198811581142379412822818478816223405270739731342073459788040778619545234708741395,20991059103942202611073520512431004888049166224334779467610219317039775992672843655863253302729211131421499654076866440051990,2562385144524194654672060242255943286245069798847304066354682509007886924756403202471410956808065434230676107670598040856,38756968555472848308217430329752818661719230921415873663187989762264929671139070343943392123971280745806078281236189863329051,201349228232417299659028349592127152381246776552015166730538494301782405067725257319148811431530424407281791014227614827752168481842366889245,312791155337426107220592568851882124751925561209487088962167914829052012479275867036952232750021077036890979588750622,287035627364585074915748105185498170067443302836629042566206630383008924326912949808041163550116595103162785189587318304411860255,6344158338535688459467549209132720967062699894151709129439481827352975370647815553986773094614052679759581015960152977492586435427747922653885873441,4660951425692828094973279813150601756256292109545721798010653048911926202980106009776837973792661994075176226,35121160727127232602670268503804435413060149860790978666398323812405692436983995824807497353814296625572273015532295299382563,4610032300084012084775137406560068136169667313024022063757503704782795530426810653751019473086347991075399076373040577828,276881807683960699421256468769017876073468096285426148849849784357269369387838417413125130230218671200190933810539319904809631014,20991059110099217201308730129451880708206067214693981433737614113715569324710416960779074495679273918007381514424516803149096,291111202706453292443875501493130608631841841081250420325755675146000116234450986541360477932900295905376049994426694508807830825,2562385144524194654672060242255943286245069806989377106544503952995402489374469659776597796257368957610014779418934885675,312791155337426103939616275801626249201398730201999003389758437879343623936214822695610699276517630161955962444954924,312791155337426106947753599810422125871890213103182287262824743733918912640303655602967862478564854908389219362782510,4599945386497735098096794706576636642764972147609499092633227338759485185301846628870134371394395754581899683091307412784,20991059103942202244068942957213071750742854726921430664068755207275174259945641428883939201251703061436839860769862400982322,68694834412396134209262392022428526679489077203029156545920038690061230786561634284269088220005705522601200303411,38178544582783034213174664963385981434736715205643309012548344683428664270195732142594515986791865481728054966771589731958068,233962301555043439782004355584941145398,1257883702847659410451693944121,234629349442088338280396619002773486906,774433390934510099261199814312944691691257058971117026302110737594738932917509530135931564665164502328958674676202619113521948086103303532952891,11539956782058857666458663346478768290265809316079359329002461804276659808808744805672597038267002586617494641016089004746506047716441405,425749258985392203246326028833987413397196159246899694405030648943020335922814714333211056818419804515758306847551845409684672990553132202549228796563799362,18418250380649432011517205115321672,1292750856901274957761869908294223361816364168289960457638255356423474114473103552479388869341598111321222964830632525932655946744097637897715026,5822032277423471297077431997100964678596649805714240537653842184963459136419382575653674961953531552454951691075185969386518223129463671978476764594787395419488,19262645972675728686697972369866873250888368992212995165168298445426708636440512601835376952025305206647828886425924659395660089913359721,506870847431563412106786617590649598837095471286500506502460685674,10128658852009237439316009844717732268625960371056074953672021597656994773628122858442687439938918095612132715,38182514079275646952862994944031146134407853836674850422073830864081481523226493726200583224272685080448690404717,1329339804986873142254622040555388525108686256353527071003938549156429208068025705721896266035972977403112953389086647374455289103514584593055113,38182514079275646952862994944395411381230667305610666929138189967528169318207666575663902979573243384683860966795,1670783279983540427893571256826655950628372448113677162631165397329332889640548039629754989603463421858247301185703646910078279802522234089749904,396238236811094316876438685614557628918859354104515583712057255632591369428301579615536765375147309797029826190569198644559667920403533619775294760176794485511736638866,312791155337426105033241670787697975617536249649389085717912281303882321136438337529399506535601582606862493994302869,20991059110099217201324409710179531772035035211130193281197704288423781646106564260256806134011517970978487525797729583349145,63734712477577798431959809002009446877671635659734784978986240158185205325519581251673755935417074021797753634202,316820165094392358775663831140344926142006818132974369110614419795194602569848785202371203562299706200754081473643427235547430299,620391779064970776076816120993470547714121209125813863573776088476,4660951425692827997175658562503802018360333720297222951913305777807166275929787397457603013839008225759968702,568963797081644042623981758118139894819376674840969598622229709204977681675854352655117617670881433206209,20991059110099217201263927851969616231840123017106912840424399627113572869355162958417328293024006088910971763734739641548229,20991059103942202244089101753985289696872136678736951497067822746398048738719664592261301882651517322834919579353679480864231,425749258760617150337848771037679593149334584132881304147944728153717563561716298977337016553350523919497629915078552829954262168572510616827117271051779583]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 55360178732186197380824615769960093775215188302492714690754708862222749527688381624554896406231264305427640527435727621980652814010694043328661084477463465240901437316603736518555037196949393225232517463141199300163657426390980093756726302598482648959766349356740189178184829799176515265919425146938989430765169860956643150745967483751603496217378152664090700280690349558975334026227627010659908271020292933592868257494608254437591212048448270333853909254966003141040967818147031773201638795423706830483832430051652001026050299984810713578322307977633124207788993050952411822224391955076073547441717798510559376583921224706740125981309675941597269264597066328122141900490713431879890411924072017848855672116662965077781013398183183073700232473991515630908343201371387469731529584791933092493656833697082523238176008194240711550149718334652139514744625463772759764506238375494249464070802720341549001294168180931205130857737747005521876640262210475472064505272882495500137304507540354739814467376052961141797059006194506206641562216128197012660470975524564961162072746923360529731525826555724698289689770682263224323807684302721441089485450323286890223399441704093295671790586557547309045635164219967517328463586979990470903888443795800634591916634944833902544856114120452208983253755662911142659057464611813483778752682013331119870429798933462358167591478097141861267690507223707213324443430415623085355419056059111750420309499016987331669939715729150157577390862178235915486925930931149385897804060757747756792648304597561369944265772237536406060869918345197979297635550267267506823070015849367800291254162010520442588040765503016121688480429418326770952175129012310767469190825454807706755626305791292882401383656253299641226798978384778241296309723830302326189816426461058449111912220912516413459275565849368045625569363431872866629822529221526950682080539546885931780496991180224278261766038543291163180712254940815383321736478022471380175378815431003242105490152339816853623351042765889463660399813074131764423525966687176599033954835912862063834217596219801961578308074700892516819319743506633108725346661327242067056004386358474043210257697715896371607842769981580086354457544774575961987317794303516163086990767776050515869657987741329798607850569428350459176971784373182329644157709427029502452281356413506856047899037861400637863559764404584847284258356494895259664521452965785883817821622759312551533501689203330865455541029029169088395521691441491400692091249127817083233833851762438063788741426646800824466387117306237231045701109796717336926099818624365710045175867730216538322852551705787553924723081083605408143271152703929158084432430052539154462201062466682574814657737743828123047193175919321416315191285567752353174261954656717125187645640390462027512306527921800453051291611720111319850794766369401090502649474905601363862844851148408066942441028333908755514332723964640121822085426645896492924798409979832446218785391996466252114963096701949046722328978676917056358992943038806362453724534240731482969339504711433204458743381182875991620240663792290090740170904294988252037671965636451025195502101865974940942435704258680642088067507422803565992827103561111924222066105793729047156257321232826821269243077873100952522525763368647816153141572439087113301207251107283671976678124599437247164963622440)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [38182514079275646952899663581748044992986500217260893800026356523445517664669296001334957571296961828428783402577,7185194410954048993993872903572802449960295527462067431608255867109090,81850514996681937284572935919683768996615172505417,38182514079275646952899663581748044992986500217260893800026356523445517702780921096480065479194917860786823085946,453161253772615786588161860815233306803409988110569897575205400505349245889855363420269472885026114686112166431539116,70911707867314023818210764156314367821008706974018668360482746,3712296990905268523730221963798391249333534622601788600936082640939838981993680558761409702219350461060808122019046604759,1408686130622419114259070333490360264267993445762769769791320915558501186744338952344146948518989986289757294295421404920188269346776,8635220854633921368178932060244218866569058661138532030378733463544111450189194413715600948226146765274320622872837238541272331458361242401445353487776063059016555580480922988804887920639]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 764773583537238942678626226372797914429498828889329346622716185153764214998532654016341400010193746673195840461391844200926634332124926357822925987617155528420621476315934509573524301865344839929906434705351358666729913422841531720026405129724285964319939273181686508787103835192218081903105733194763980414941877026148116401554837822536796517254489594750287599013697134185402145158862436120962883812249192357683331677673784510841949387279140881224448534398447435928452940086183320788714173603119304671021865128386129633450901683033146117515828197379699940959652067321716972450520954696870349786013526192961646675480336436572503778929873606422184285647007443459768479307173825293698031134146935801616544424778435474552350287162086843285910215116666897160037752455362756463448756789379972382131720037877903830883683053668503606516849837177854536104660833585097371285752798986122030278342912142547567389167391711647509093331399892782668203254807081297498753847362756725599769992156987163733147917309015090498373894765925056709725398124051964906450684156177108915569218176348717591254097373970536084621852710255874863482653718165628003215273260535708067306095567399622903148681566974940752886151425722286131595830403320300551557913997991083996454223376321070073563651742435536596204463205235746214714115989067555168456983700623881600165019966453583128502944115396313430143737994418270515602375516542907724642073206618178373115137696092712229394843513548725263619399396701887480187170700339072833601518256445044871795921948076304288925481596112143908777556667846979900204091606023349881931348345900126143578610826036322380269784314574169797038619433745301369634372197366855011052176470855168157625037759043028105306968513293007785946686934762916007341487476851982331740679801488419845785512025937979964661568596563938074627745497975716949294080093614426996342208212618410401105149951791556792862494758612447618481902965399566116172222091919354088505460167873374751612911578317804052344430691931043624730685375112909961975016733024219553714788251324377198645292476446457206233600153943370237486498540455601675117684957486766112217670238353714179517349316524083135685665587983986676959566467748416989891378151834063751716916514054354649733446320889574600117390885818389832124452652354162047405151991853021266752037409858171709547083727881717277862956378191812480202351898476480857013105855420452649998292616582871486600264003477155139089338090938790713645721986165175113629746862609579242273703928729823099867840336009891898918787745938127629317548051624090059366554774561549963178301921440478877849891004205469100843467516312810737312177728063294966124281997596235270428811808993171805992662419117105054411331064096205998650638367791726482266956134390851834455098354933487233366946580)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [94535325958626159689721624627007633986045371752437691634827066792963924166393139333624802575261458567371456565635917541511511620874332651856,3712296990905268523730221663408911072498085146330638840068730453727019868876710233532532641566483262753690653821950345587,4974523216486747121835141333306620002223805705328848272301277390684603,249128033890270902242492240698103903948118476184917037945524575679898943349620189180577533231610320303440801282956965330204869084,774433390253065500178199548944446537613683685669509421887314576116421428468676917036996217126843367436071548215184966238443129044279317688861152,69453588510942876296872773207780748879318441753048046706815150049434534995220428189966399221214069217,287712548676620132466484615576374454287804640024276440197334586595628927068642403507650654779106079756371186816264568046490862050,200727544901150463775310521866016375268,171958756290460425845373194100058981043241592030093003724460149387724080557631405575545419323508807742912625776866281346073477614,46900359244253594722494324215251985564655989470321628401235099425332956908975728683401350958052005207740975792623,951960969014077732363209908714660048451529789756180388308145298891144080326359837363274294521639903281648,826535263452120696571993141002827168876717641911040014353745909237171735540270824421945154898429904798193,568963797081644042624528163399518206611074510473920312524234600714527332691440241879940146846755406856690,568963797081644042624528163399518206611074510473920312524234600714527332691440241881120900599260037366259,678712110468385618675201950485309846520689039093553145050346628573561472042380202026807240342503835156980,692150578921452443938546604168720512189418912076961042259746563179344223269461167699092505302133477851637,745904452733719744991925218902363174864338404010592631097346301602475228177785030388233565140652048630262,790699347577275829203074064513732060426771313955285621795346083621751065601388249295851115006084190945783,844453221389543130256452679247374723101690805888917210632945822044882070509712111984992174844602761724408,857891689842609955519797332930785388770420678872325107842345756650664821736793077657277439804232404419065,916125053139232864994290832225564940001583461800425995749745473275723410387477262237180254629294189429242,965399437467144557626554562398070714120259662739588285517545233496926831553440803035559559481269545976315,1023632800763767467101048061692850265351422445667689173424944950121985420204124987615462374306331330986492,1037071269216834292364392715376260931020152318651097070634344884727768171431205953287747639265960973681149,568963797081644042624528163399518206611074512080956448471192813864994275211750962135744152061576529166846,568963797081644042624528163399519090061581658485624048430858517347641143495108015566931358678796445270527]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2084803283970873651090090288944676739870208800367027288228826378808867541529018772238094054527037611263527589748334153517004136812499758083860784632603272080399693890255128246272092444211755644803968988480264937953226754876762800715705761727484173553701734289695620537750120167673428815527580214353318133847162518989735664770986092905570657764233812588175415141359541503904373226346804207468008631268147767018898725590094719949706095698568656937483068337318660619103860817337520834503718383139172523847476862182276771125070181798851933467599762846541666613761310140727735162383266266465345481969054092081607059027470171368577914632863331990185166194672378342067556620402215435316462744257321602188027580374867496546702097829203483808284272229354271303798817730242816152486942844029733272362834342903219129196312009375039581619460729718345125728624442506930441679736431266970137099194696456534942708429017546532215758270301679407117855190458660477203032535482316397940036762140699929251754107419276221665183397170115141746569626753274870203920731646023743579305978152430657894640483101338127370419205848161469483507687014981436978452736293667965490703444061583276992248166716360972535602890569910420212991026053650457273993079641102301352213969578168450620697330060312832448605164921441690286005711485028308331480451525742606113710759956739704211848491246801783977496110661084369311157288144090141855920178888957654195082189123518784208055271236146530838098380260808632802432854889179194612553680053942246818556238227333912360796722122347850050487925121745591694353912157190580546957130825698150647368428261762541755500402241428463398144337507471562473158905222996585890482145923217355023389410998480559140743041576541886233261145783118512332496725755503586578754393876771884746997837546852292401187853970495327139868786216993940981886879437568518699707962449575560736117126212375523441891199975043855478043150151422949169950096428541627177219405794953109178348494799279490004024561610160968384771712867582469434137814600474740382347135971291962306272488809330548641401978380142501257221202106368739704684454713142154298125069199324791453368365469000189159585401280619750551051657723374565585574130412061209734611819076967652204682521572333821568754641661196165298044757060599840105287274158770225169262173745385834439510589493501976406247088603882052498019250497864959023265202129623180257610127452057422245542546978138906149331491481655312853461145570103386911694097454466416242171427294136644906021508155817456173069044176119697425672463832586444099382516294769132636894828971519408237405924303242200562483169876313464357957028126658608313013870409277929676001572721894129925888126872227962467120939690933046942053412006195000241616500620425474828526014192568091008568349245214254587937455612885639472283771218874265684934364897608110917568027758328111227842511138710194548984386005324698022708)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [568963797081644043619842495350657534790918706787733865278248345491630041072693762580008834712437929394688,4660951425692828082741116822623057803208142205561485944315209405573010820642629418739975631067784096245727745,4660951425692828074592972917285113458134359451923973300109335830909265818097905362045621218651045693501850114,4660951425692827997180134775306911470437446357772511445032705193343207705996220098848546847722366324522992131,13720711422818479277750439764857499376366729928006900502873100851296591757756975620990208565669657258401620957973473660444084792037851652,69453588510942876296872773207780748879318441753048046706815150049435265251097842478649041114997310100,1292693544441174159467785176362577029128401951659852676043764176115644139061268930777840445579021781589437939037785608424210036928986458141868716,69453588510942876296872773207780748879318441753048046706815150049435752028928330118739215849028174638,69453588510942876296872773208443343503369155415586041143138918348766903076843413120861019896274862941,4660951425692827997180632037805262935200077780278828374752493860867950126501311967947309138752460894733714355,425716019775700248216039749103012441932413183726029458415390885114278040720193364605937108052795905854417045915564545446738249760890878370149935628288612292357710267330,4660951427333366291461404145960671347611782161753487262893287743744691007283737195422173452404542873834472387,425749258885496249635078458827471393886514383675018926964268908337651027946715911287218822579118035517430062868193845606956184629265053853949067330924430335]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 20983311847279080763147676512557459881719537345200332755960706461312574737015407036694855450649318631879707814598544604215538870466084236760471568040882040777175643242774982532369717584750478973052390481171647138365014240876969545791574543852848352894687277174487072125035321116815583791342212513319994492134300673067199156484995061479012120903787175381347904857086547231878195921708443015555922329581694428900404357040320654464962915849324242956114964263044479420181238393986191909562213843343379779844799753157270858776962572333586396580912013308184678987835138939036574280636896158033552168441232841915224422910569515843360994679121306295071077963573751023352505620756770604208141894548573756552272616135999157184877606547438810294389205739920749870669938200167906850269634411882208113740144214139002089681489398994124268317441323205795143067106295636989037732619679487181665919756716439667389636501240037796112798258175535214580912067618206503413007769278757770321205570685323289515262736887342147442759430855941591088711494967726067642009639872296397269806673324847582543589040722933331156963622333254232016021125695973070539458850161404773566638757455284520679219804117476115713297748753617823527462448834662272593592523584902386169481085143923854822732579459043950519817415081997223768575116760750891719617562622239088135525344617713538861074058502275214233943452272671652786910246798951478760228783870629369187111710114338180285060846702997643740326362936234264282626326377815134378654474540460237176905876111710306808592102934679690268607216984411752643544394080792526343550721921185640127414432686219833397484464844793715064029449727682310225338332761352764668714417501971726609258155745387609957800639570691409768460831016121577893457003445681808623686020671482685085118208346830730747371036860840517191255181172787030972527977654364519149441226290864266433538919581770219039003457674918478563959391894588198777606159129274896444297626541770527683230951451106216914369942949476461908242058574851940584734133711481581751562360442701929857534340114745415201024119215733114557302481002509025468800594131395542974933810239354855296119272934606431216279109691176636037205566926147762140013523023139418896925064162517183464664763772958900589316097286188790313610181405264623033838926262988516606012622060470495054343336223816512283198472424659205412374528837046972162730764823156110391263153931122255259651117080260708185635247568521323665135414224700157544774854063307131696506328748080837780219439440011360784448347864050102514067199699578503966596201872284715445815819171710620369255806436970654699488840543144760849134953282347938976513179843470931640888056704679577989449015543497955051197377437861579379603333277750348351450677848332608621913919899531232878351869689458755996907019061061319920957438707355370402066542235045990094)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8478221253777206579208102198215423447182426971807622889015521246268864123068747375416795486864626]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 243 s26 17408 (Replay.Compact.unpack 243 17408 872943843414968296931717656270264113781439114565061165951990499748810386990094519684341518300664215512352307859416210218562783650620782488230752874008982771245024309147237155597288182516858778594752766476598289137120981725471060871514091414250732111887471084763420018296703025146780140598822365970595992067316586642076274703210180282052447117784415712581015347423690998218658946972691673220402540178872838120022599960666161306984372151376372225253051315451795024357996282686547712222437993146899075465684682348225073499377537316513472277120327445780945239962462576834215303227254461128604004694866578038417690694122552786549970547774613868789616908112870411611157728454761651720487534186226082522746567342996566210849173700178582552802253396787224397442482931194877664158213931087571706561103884101983384919397942930175101242126804637700771875203490254334146922085119999209523957585004467345730372334888554351269866963941249975239443785828594087548912083290739544826356853820967332208170605324593132402205142228670004469875231371699833042084616516575369547019586624655955273747020191336401841301036693850336741157397447865502013830766693647870050029834042933776830353800023383211667423232269763155980780884667781861576207229958193795270139803823239579988453513676883203008771554433558316582256)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699979789313877437334934118577851271123001175033711198457954312 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17650
  rw [show get s27 17650 = 32566525340634699979789313877437334934118577851271123001175033711198457954312 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699979789313877437334934118577851271123001175033711198457954312)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699979789313877437334934118577851271123001175033711198457954312 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699979789313877437334934118577851271123001175033711198457954312 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=193 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b48,b49,b56,b60,b61,b63,b65,b72,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b32 b48 b49 b56 b60 b61 b63 b65 b72 b76 b77 b84 b86 b96 b112 b113 b125 b127
