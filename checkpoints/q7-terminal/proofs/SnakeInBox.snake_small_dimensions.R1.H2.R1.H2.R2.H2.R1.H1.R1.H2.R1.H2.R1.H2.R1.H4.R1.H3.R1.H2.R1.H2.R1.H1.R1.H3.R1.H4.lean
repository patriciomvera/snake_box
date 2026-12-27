import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4374791) (.fork (leaf 13745036271623) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697)))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 9346855575561)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (leaf 18143082831881))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 47832446984199) (leaf 84114854322197))) (.fork (.fork (leaf 84118612418581) (leaf 84118612484121)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 85216110796811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 51129505521691) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53328528777233)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)))) (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4276531) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 70926620696633) (leaf 67624059232283))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (leaf 4211007))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4260167) (leaf 4391239))) (.fork (.fork (leaf 57729259970569) (leaf 57729796874249)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 52232104501263) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4342095)) (.fork (leaf 4391247) (.fork (leaf 53331750412361) (leaf 44535523123217)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750363153)) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 65427317907539)))) (.fork (.fork (leaf 65427317907527) (leaf 118205486719063)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 53332287348821)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882121) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398278171)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 68725987057755))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (.fork (leaf 70926889394269) (leaf 53332690034775))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4391263)) (.fork (leaf 53332690051105) (leaf 70925010329633))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4243813) (leaf 65427989127267)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66527500755017) (leaf 66527500738633))) (.fork (.fork (leaf 61030211084387) (leaf 59930565173323)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 61030076637231)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169006))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4260207)) (.fork (leaf 4358511) (.fork (leaf 4334095) (leaf 65428794531939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 66528440377399)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (leaf 4260215))) (.fork (.fork (leaf 4325751) (leaf 4358519)) (.fork (leaf 66528440393833) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4358525)) (.fork (leaf 4391293) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 69826975096895) (.fork (leaf 4235779) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 74225961426947) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4571535) (leaf 88520417992841)))) (.fork (.fork (leaf 114909770817679) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307055253) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 88520954929177)) (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 119307817394313)))) (.fork (.fork (leaf 88520954814489) (leaf 101715631349785)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (.fork (leaf 106115288539289) (leaf 4473241)) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677861009) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4571559) (leaf 128104447402149)) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 105015105872015) (leaf 105015105871919)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 131404458745903)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 133602945163315) (leaf 100616522358839)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (.fork (leaf 4473271) (leaf 4522423)))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 101716973658265))) (.fork (.fork (leaf 106115288604825) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (.fork (leaf 141304358510783) (leaf 106115557171361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 112713432342661)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 118211393151111) (leaf 1124119076506712518494186946630)) (.fork (leaf 4407751) (.fork (leaf 4506055) (leaf 4587975))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 132505178595533) (leaf 114912858316945)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (.fork (leaf 1148880900271092483463989821520) (leaf 1148876064014398190837610709072)) (.fork (leaf 4489681) (.fork (leaf 4587985) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 119311441764563)) (.fork (leaf 121510330785941) (leaf 117112149942421))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4522455))) (.fork (.fork (leaf 4587991) (leaf 119311441764505)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4456921) (leaf 4473305))))) (.fork (.fork (.fork (leaf 4538841) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 140202699612375)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699579551) (leaf 4563499))) (.fork (.fork (leaf 127008962797667) (leaf 129207986053219)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 128108474425509) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 132506789388457)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (.fork (leaf 141304358904047) (leaf 4407791)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (.fork (leaf 138005018599603) (leaf 1238016210762704572061983342708)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 140204310192311)) (.fork (leaf 4497955) (leaf 140204578857147))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578824383)) (.fork (leaf 140204310388927) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (leaf 141304358904001)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1925227))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (leaf 98418035154991))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12215017526)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1597587)) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 16107044899)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 131955757547606)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2482187) (leaf 2482315))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3596427) (leaf 3678219)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3793035))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 23690608656))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29461970960)))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 31609454608) (.fork (leaf 33354285072) (leaf 34293809168)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 42 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4071571) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3350563) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22080241710)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 27448950830))) (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 23690919990)))) (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 30133370934)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34294120502) (leaf 18322292800))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22483042368))))) (.fork (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26106921024)))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29462364224)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 62 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2482371) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3596483) (leaf 3678275))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 23691100236)))) (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 31475728460) (leaf 33354776652))) (.fork (.fork (leaf 34294300748) (leaf 18322407502)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 23691116622)) (.fork (leaf 25301729358) (.fork (leaf 26912342094) (leaf 28522954830)))) (.fork (.fork (leaf 28925608014) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 34294317134)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (.fork (leaf 28523003988) (leaf 29462528084)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 22080569430)) (.fork (leaf 23691182166) (.fork (leaf 25301794902) (leaf 26912407638)))) (.fork (.fork (leaf 28523020374) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33354858582)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 26 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 47 0 (by decide)),⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (.fork (leaf 25302007920) (leaf 25570443376))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 33355071600)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4374791) (.fork (leaf 13745036271623) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697)))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 9346855575561)))))) (.fork (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (leaf 18143082831881))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 47832446984199) (leaf 84114854322197))) (.fork (.fork (leaf 84118612418581) (leaf 84118612484121)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 85216110796811)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 51129505521691) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53328528777233))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)))) (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4276531) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 35737953558581)))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 70926620696633) (leaf 67624059232283))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (leaf 4211007))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)))))) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4260167) (leaf 4391239))) (.fork (.fork (leaf 57729259970569) (leaf 57729796874249)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 52232104501263) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4342095)) (.fork (leaf 4391247) (.fork (leaf 53331750412361) (leaf 44535523123217)))))) (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750363153)) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 65427317907539)))) (.fork (.fork (leaf 65427317907527) (leaf 118205486719063)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 53332287348821)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882121) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398278171)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 68725987057755))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (.fork (leaf 70926889394269) (leaf 53332690034775))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4391263)) (.fork (leaf 53332690051105) (leaf 70925010329633))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4243813) (leaf 65427989127267)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66527500755017) (leaf 66527500738633))) (.fork (.fork (leaf 61030211084387) (leaf 59930565173323)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 61030076637231)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169006))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4260207)) (.fork (leaf 4358511) (.fork (leaf 4334095) (leaf 65428794531939)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 66528440377399)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (leaf 4260215))) (.fork (.fork (leaf 4325751) (leaf 4358519)) (.fork (leaf 66528440393833) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4358525)) (.fork (leaf 4391293) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 69826975096895) (.fork (leaf 4235779) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 74225961426947) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4571535) (leaf 88520417992841)))) (.fork (.fork (leaf 114909770817679) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))))) (.fork (.fork (.fork (.fork (leaf 119311307055253) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 88520954929177)) (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 119307817394313)))) (.fork (.fork (leaf 88520954814489) (leaf 101715631349785)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (.fork (leaf 106115288539289) (leaf 4473241)) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677861009) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4571559) (leaf 128104447402149)) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 105015105872015) (leaf 105015105871919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 131404458745903)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 133602945163315) (leaf 100616522358839)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (.fork (leaf 4473271) (leaf 4522423)))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 101716973658265))) (.fork (.fork (leaf 106115288604825) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (.fork (leaf 141304358510783) (leaf 106115557171361)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 112713432342661)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 118211393151111) (leaf 1124119076506712518494186946630)) (.fork (leaf 4407751) (.fork (leaf 4506055) (leaf 4587975))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 132505178595533) (leaf 114912858316945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (.fork (leaf 1148880900271092483463989821520) (leaf 1148876064014398190837610709072)) (.fork (leaf 4489681) (.fork (leaf 4587985) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 119311441764563)) (.fork (leaf 121510330785941) (leaf 117112149942421))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4522455))) (.fork (.fork (leaf 4587991) (leaf 119311441764505)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4456921) (leaf 4473305))))) (.fork (.fork (.fork (leaf 4538841) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 140202699612375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699579551) (leaf 4563499))) (.fork (.fork (leaf 127008962797667) (leaf 129207986053219)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 128108474425509) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (.fork (leaf 141304358904047) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (.fork (leaf 138005018599603) (leaf 1238016210762704572061983342708)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 140204310192311)) (.fork (leaf 4497955) (leaf 140204578857147))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578824383)) (.fork (leaf 140204310388927) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (leaf 141304358904001)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1925227))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (leaf 98418035154991))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1597587)) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 131955757547606)))))) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2482187) (leaf 2482315))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3596427) (leaf 3678219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3793035))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 23690608656))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29461970960)))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 31609454608) (.fork (leaf 33354285072) (leaf 34293809168)))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4071571) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3350563) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22080241710)))))) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 27448950830))) (.fork (.fork (leaf 28522692654) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 23690919990)))) (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 30133370934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34294120502) (leaf 18322292800))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22483042368))))) (.fork (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26106921024)))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29462364224)))))) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2482371) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3285187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3596483) (leaf 3678275))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 23691100236)))) (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444)))))) (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 31475728460) (leaf 33354776652))) (.fork (.fork (leaf 34294300748) (leaf 18322407502)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 23691116622)) (.fork (leaf 25301729358) (.fork (leaf 26912342094) (leaf 28522954830)))) (.fork (.fork (leaf 28925608014) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 34294317134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (.fork (leaf 28523003988) (leaf 29462528084)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 22080569430)) (.fork (leaf 23691182166) (.fork (leaf 25301794902) (leaf 26912407638)))) (.fork (.fork (leaf 28523020374) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33354858582)))))) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (.fork (leaf 25302007920) (leaf 25570443376))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,43893531317140859200334999466348546,62721974620447916003339,329669314667782341886561420658827857938,249914984625692740376979467474434691091,4476666847251496850742612987971,204715715923834479875035254791665913926,2795589178279578608743152335584827031729545696354209435728,43567507215594198805125342282715218,252573765135816230549585931142220648531,42512821916204311943080085215842388,180786690887057399296261342489443831896,252573765106100831984798803976665862235,65041907921175605201674990179909239969990794612836,180786690887057399296261375476134842478,4536095224758256227553485590639,32886730854116157514563312765433374896712696565875,4496476306026850073976747790491,329669314529127012267222960764056244419,2308629783299049774904388932634775343337770,233962301564917945434038904101108486448,15482480792338924934172622309597849822797306263544966145546078745979289410067822121361,36348613619248819020206102291976597,204715716399240931661029344854877540759,43567269502090665129625028923593114,252573765581478272060221599536183153052,180786691055417244786286724495748370846,3169205089899514502266808701343,281811994949073091083036218040371122592,34400878286054996355003299541553571,140940972452,145237709221,110339658151,281815159004971260743622292214492959145,252573765135816230549585931148931764651,24989711405599679413259709092336045,35569088025425112076719,42269670743487100654289191162679731,149531234740,129667010997,139865002422,212692057483959033993285391561339703735,1110809261903330631583892667912791297888696,212692057414605377573633345066795798969,140938744250,3347527697054309484932488565179,129667797437,281811264772426257750606996552715342271,25963385923326578785330459764068801,285803329829589708031888176537700602307,1484759985806680735895459857299617038740705919328588230,30507200271690417960916900147597768,2991094064391856910206391095754,26854801702185222375792807223038412,212692057929625910616795628322530791892,1350368049757174108228310409319581694464473,329668097554835392535778668967513035226,233962301564954213651349200758264304091,212692057483891333409445156183183167985,159158918131892396883107095418704171670946334316221891074671552847921872729867455846322687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 527095075992309150897374537712158244400927863248982173485036202091824462728761044440226808291694606117168167270884213687600214812540592331262740367274499833517219719560143075410915249175089657766419823552452474074266030937484466649459820194512885460980651407639403795360121067127291852382045087427171993787097033121551871308204541718754261948004435325123169008774266694740383416437214209687232370589764054789820549006079436084649608523712732834415999275028826099404710924848880724514046237989326990786249614528933462968680974871164848943036609369502464157154379738058078512933382973387153866947500619491406882603050053345090298511102337568466774684168741311582421597814490465586947759919492016662276592591873731569007860446688604571748908601407904797587050462980306256597774327344075893236392500919646315101054826268875607325088464574333286671257029833774457389207373386878181035786415512461614550029524403324264375660490946328605799710459871798860668998444502605458254317127812367420846783264056431349777936392595692648873025468970020558374941522570626507206881440966324826637364948935726316125825252039987061622575875425924289767023617744972553119726147198136934027217221771428739517588951385608225667096603296852012321386182910396424809230598294481518983217955122147135416106764607044719001888604376341105712853836759838918528825447588816443905871104369967950223894027327762504294393574780681113165915394605870847406658765018996411855768728387683251244804384026663981033464927989648163319857948351673058353473167210288860943448167836574444399631620208025870205818344603739121281818334032432217235176636226090104597456345774968549432517057802902826569540283800597013817177987703292486598924758423206707013279797161994109196083268077668868582675514303442391985647959790535028920735747187812102157351179613425669284901420007739226533828383895068560955928494472678935847909953430371026917883939219640099510873088263725514816291433804729133946609783347854553009043095502838790933943481107447588254959396935345661118972449216947845569476069241525578494865737017156116827377147814320920394045209937752240559471527532220137362921501456459957862728586787453384040759750359567261473282104648526579495080510136658513372918052506765735762519506972906237911998354887946433278154413771890980560002653917169977441471340688789156915900288801989521531261584974173345742297932001815524276846518656759946508273389975986311972990394194656898594434451991010468569259499191870633209131014068549655215794801810308460406047823199970176476210308347689834607983756618216207521100073550850877377766549633895136065404807194081999380342004503223962458428969392844265270234703995827914330692651826136671403869346389346975200750262089666570197840854429673571916366829104227649713272294212366738414953909478296234264027664872364908815488079361809437491771897429686058220842616316053665285522971355025136940891321162064945784538225076219203735301659363831898215131262954479231895637307958945231187985051613566546974490231950447417970139748285356854120395514278727664720566645936554964234638230928165013266060804558)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3169281252668872079474821173770,25962752021863400093065534578921997,3169205088866370713557492830740,34401264525765547754731697400451606,43162096766047774152942870219264538,24989711368122979023220606944547356,43242750948432238402841872903016991,66265298808847388578337,285803329997958015855437189731939979811,30830530399284353119650688324735524,252567355894381476621443718037472711206,25962722349988821341376621411570220,265862475835286759219624245176182510130,32454242362093741088905258800255543,25962752089563983969351706162401850,38332765794205294948896292913901106575662806496271266767997588815757580815310978307950697740768515467637266944574,271179956122054274810828167504234025536,40242836246231324739646833957540417,285803329829589708179498160130666992194,212692057414605377573507233281307841092,25962682735907564155164629111149125,37321971159045143031472553543995975,38332765760606389352187142915723614610887459843705553812608550782037527135832388612562374820405832599090143269449,140939268682,25962752089563983807211123655053902,904032306555553959086944797447808493758212629883982417,122047429718497046194311240301905140033911867413078,42594189297145527381072347183256152,152295843296846202847235207263577370354570386415743571732039636039151657036400826100764038554248647262,44542568424457712653901311507501664,41945152189828673927506035142103653,38133366589275718217158620500136551,2733473160643470340087429075560,30830976061325863755319076650914414,3268289863133308068728265839215,329668097554835392831448998308226798193,1137509385371621685994188157317080332076561649256305267,40242826342711010456606833787802229,34400779250852148744550678072136311,200727545010068633427437175704557556346,150108592572063190922862705036459748989217216984850359295613865432741704037201450177540525377225593468,30830530399284353119650679734309504,2911758290802529200292499755649,233962301564954213651421278145123488387,4476666848432088471460024291973,3704068939758483449699226030726,24502874109260193320881697697501832,265862475864968302991017218532130722442,24502874146735860711267074377716363,200734117808355358642840545602935657107,329669314667782341886543331485206188693,265862475865002157194043504385235358366,249914984625692740376979467476850610847,200727544534696031564392312861161362080,380176407275923842260080016913644009504578146004177569,180786690877146625427060612515202601634,25962752089563983933327306921513636,34401264537855543892709526683783854,42837340469862738669863241236419253,43486615319706200879726026239840952,149835186231465314432494010667714433290589821345651197529431723696418520052556460371724532516170863293,150928811593856820394680261781273243973266406061097803747644608999623496552156148333336289104682390206,45110475893359959425771834543510208,138791064257,138790015682,138791588547,138791981764,138792112837,138792243910,138792637127,41944676733798531495709248820712136,41944914447302065171209562179834569,139867361994,139863954124,139865526989,139866051278,42269195287456958222492404841288400,42269433000960491897992718200410833,145238495954,145237447379,145239020244,145240330965,145236660950,145237971671,145238758104,145239806681,147921341847280178998490202809342127623864047553957146859188094826331751038002074254317012200202539738,147921341847280178998668071218986514595905798093619636647559174415809811178257006438903958486275691227,146312434397,146312958686,149014967209671684960676453922900938306540632269403753077400980129536727537601762215928768788714066655,140937695968,140939399905,42593713841115384949275560861864674,142011306723,142012289764,142013141733,42918232394773811676058716882440934,42918707850803954107855503203832551,143087669992,143086883561,143085048554,143084983019,143086949100,143087080173,143087276782,43242988661935772078342186262139631,144159773424,144159970033,144158790386,144160363252,147384931061,147384472310,147384996599,147386569464,147385914105,147385455355,147387093756,148459721469,148457951998,148461097727,148458738432,151202217934454696885048956150018559671893801700296965513826750735946680536801138139152281965737120513,149531955970,149531693827,149534053124,149533659910,150607008519,150605697800,150605435657,150606222090,150605370124,153389468659237708809421458377136181037246971131190177950252521342356633536000514062375795142760174349,153389468659237708809599326786780568009288721670852667738623600931834693676255446246962741428833325838,42269848960903835281478738002481935,42270799756893072633023721590887185,43811946032154885476094455557788434,44217594224227918884573400583508755,44542112777886345611356556604085012,45191149885203199064922868645237525,130279922101853633253984182421229277974,45515688248320401180953658309939991,44461220852975272587126889360790296,25963197756440607443559670334100249,110464673185371099793744500989575936292702249820490338655438221153993578472697560944505420948078433050,37159692081219635016118158491751195,36672854840490146402280107889759004,30830976061325863755319075576124189,37322020676646271670718814619046686,32291636424574613711617968346075935,3169281252668908119266956415776,3169281252668872081673844429601,3169281252668908119269103899426,4437086614293784211702045217571,4437010451524426632295009489700,4437086614293820249297304687397,30830500683885788332523516058833702,3763492480381300689683561190183,2614577723545570838075144278824,3624840776211147409582806471465,3624840776211147409582807520042,2674044787859293618926168249131,216680227991626147812073671582868935468,3307889435804919377075756274478,3307908778618033211142551573295,4674761435005335321266385851184,3466384448673483194015612343089,3248480404358026903089242706738,3248480404358026903088705835827,4714380351965818014969986159412,5051104882929962842485103203125,4575694797429831507103957062454,4575714142308998702820923478839,215350837716757361802056450171237143352,4575714142308998702820921643833,4892629212726920901417802076988,4952064843050818288247933375293,4833217762395335503453115126590,4595523601084369933855959290688,4595504256057592763350442840897,4437086614293820240499064181570,4437086614293820249297305211715,4437086614293820249295157203780,3169281252668908119269104423749,3307908780684086572791647114054,3307908780684086572792722690887,3149471793893482829642153792328,3248480404358026903089244672841,3248461060364195340917863093066,3248480403177309174984658391883,3248480404357900795702069695308,3169272794910591342927906902861,329669314667782337311174340452933964622,4437085405367964597072870511439,25962722379003041012127721604518736,329669314667782341886975677055876207441,30507200268063640538086415674381138,4679292695660028627161726761775927656093747013910304040951514036365128009098292932346323304775367381947093843,36348613619248818930118715507741524,135596833728433914988178060551520260949,38332765760606388951689567712674137244381184058844288211290768300243894858889482900913700893907985988549416686422,265862475865004575045682733644121641816,26611551472501989533895802172478297,2896563935180329289225474785376220488995675,2341300877963929563555027906908830953804636,249914984625692740376979467482219418462,353584789282056866021444330250694628194,38332820851609453471563334892712835267020769001427272532494546517086058135046327329459575527731952809887502799716,285803330275256584802972368094839116645,9318387089937058388434854444473991839484224814591615701862,163707095676245912167820605346989001079831575925611,30830976061325863755319075576910701,252563705030931376126233574522846286703,666203901988613011674718520182807380558437947550426494230444120580672310097669161887311042490993740737803707547226995,354247131342993247830427383323773178741,6039725808041647877339544130109907239223564864956371170596897389024120,249914984625687902164655577960015369081,37484418632984506334753979539854202,305740289611161948329642283204863234940,2572472061267096390572946381932727485450638901246858418520107117309069707630897900069150190252613928332332142396686046079,149835186243697974260635193752663677051880805424224789482303917676904123477173613877373840624137114497,305740289611161949215212099532488086403,329669314667782341886561352488838501252,329669314529127008725412001644814013317,3114405128403832712753000328021233302698056496500839650182,2308601204166914234778217746422488242590602,163707095806914341065460975316924850280854010991501,26611719851690145441419647567270798,249914984625687902164655582358061945743,19983809010724697684683687476414479662195315602,157122042436485520159703673733862617460938336801683,25962752094407951443202838046872468,2700651025758472939899007879572004011414421,3961659608259324773984574411670,36348613619248818930129712503493529,1677031144686099795064038543006562897466267,25962752094399687139712835882324892,26855039444711831132089280185308061,38332765767326443997991131805220693778304950716880784798193518331957566860131649960983906529956081667771199493022,233962301564954213651349218352329397151,4575714140242945341155717649312,233962301564917945138891016528707687329,233962301564917945138872997732151694242,281815159004980933183323050757386933156,153389468659237708809421458377136181037246971302841652975522134898826072917590795313525372796631356326,200727544564406592507241439458740343721,28559851265248772599960081387230123,125502021918254306773849923391030895601035811426964209174195025700107792936463403225862948421789389740,204715715834672574343773432228915319725,174443973988401363246565036099699655027577094983116954663274222511,233962301564917945138945061923259388848,34238985495089327422093531833013170,37159860451945310204367207345001396,151202217934454696885048956150018559671893801871948440539096364292416119918391419390301859619608302519,233962301564951795799709984695933473722,233962301564951795799655930503409701819,281815159004974888111430989679873495996,25962752021863400093087530986476480,32453905642403350847595833979311041,4728248039213607473803321072649480717419746242,265862476172013705378482625205320029123,751327671079381300143742187551609514912241527158019013,36348613619248819002193903611188167,36348613619248819020208301852234696,36348613619248819020188510105637833,196210475538831934647383962920441103879534943507407,3666789717468756055520180534594975302442822852179804280407148453794773,7405832655303098032860191661111268814701209764465127920599,4575714142308980684023291909081,168821191800840131848027118312841203506587338118108,3248595254672217664877706351581,46826839702944776074259020208796829101930893521090981702463574285910283234,30507200415553623602824284795048931,249914984625692740376979487273428685796,233962301564917944548577176378059789286,5051104882929818621716259116007,249914984625687903935543013434178900968,249914984625687903935543013433910399977,30507200271690417438457553072329707,25962752021863252519134941309998061,1677031148742631301095789977472634523882479,36348613544294532688325962169226225,329669314529129426429441249515931177971,233962301257902770029004739477326795764,36348613619248819020208303999816693,180786690877146625427060645501893612534,27098388734991847698855393933857784,2700651024622628291530767023158802714629113,40242836246231619401088478442165246,46825518616197769787405677231235006635960620669913734714176096079003980799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11912792927210288641281638304660245666142138545197778800655319075874574684672418800049237212277685225653270284604841474731570222252831223754441660700134073814977432235154274611102656708470052143248512850957787633651771690480053583259368133801339270883858667959094971884383589869727409106747804393812525296791028776678956860244934355341057256863885987254606254537492033451010022477035433855816095954365224941110386703841736009903201241494699319719306086294799053755402971262691921814327209047176279338899662528922146138149093671872554708836146340176438343422655245653118103890243735614624490530223538525114848301983128045656971908360608740189896707010527610118178881191106910161209215966373437900085695320410574302813455476381090027410624306883525955350520852263055147611509062496122597187199869460147597452652933192671551353602158137606484193059489482750659742891834594701081906293499387860133575671402311604180156722661469481554936252983420818371867339829922827912836328736366084084115097052728232655578060834959284950145082146456835361512661714092853350820458036474847682627137151457506890099066005540420966108225362969565562724283232783168658563716445553434935056838166493096959296170014854278817540447395833054318061816920449590984406848975753923311648174902009887511431975691178722386646131034631205887319789145444073567208170567588275962770356669727895729068781457251780450028464871710759234682853874334354168119889205059234491481719596958433629704769434139470163238676300250967822256480345517358995940647142725083289770775808701654714548035405494639436244569568469613651282264012011386695141555433684215329073072450499864247607275570982882631885107491266251629706963913619273476932154081064760965190829847639270957918745429984540177858937730874667471610524789240587329742894944140394015309515942711898586729350995178536424706128283772821969573378862462670265837098332011411958451532490424188028571900299986560278729580398387470514254838937771230977306307675107357255913080349594381476206860368621854323162330692455625662548833491054776962649871217879384646908533138262319297782125500949518991624497740221823666245100018210417071888071462391133650358220753164720356481731537371748452006259738039137613055990846453688504105345787501534967988931468028969061615325739822500824678769039893480774604817992992867041581231425006917141899813208066660141026083087541473570782080167857763408478368709975231335974536260944810443927862761862848899254396110570764162108542651233885964135120563810993098582909337959527692011046547480049991029686957435788098933134722639141989641662894403735552782647790980181092216723054504331047383367254916750934016438300684838726155102818933076840946290404976925948368371910966625087184678406290135099787014738645238294871444121577577845145960554531908474235309499123090657332599623583243615553012125059528497740646817358946975009449219689211337509179263764730545146222053146472082217666708978701336479527439816462775579963915578882472890448013890652873727342233828050909720885759223579721755892483549465634119724458781830233832068763924499941432051385720982924435772227955205576858918252935234753653906417914042174062526534895845383053264388237181049205590760026237398957348213942866353538626569936160969934766735452381904986395945744617061681242887646086838045104834440786894952227847607601388524830261857563847673010522513034911746463158392507649127609540097138115574154832600005798486667902483407476563259321769926156729220618796234823520231781184038691582964010936516053788983493200049910800721621569922902064608813942246977183469909896344666089314355831097853157740732465266508563274304195799244945847773192747054259661933143338656420058713174666732034158027891472969888246929305014491597949831169155091357218761252405455444888436545010778752480222809902885264096473388451810575331796837186522824678734033971353474424124744196949447485665692845721854217125202803699089579402893485299419581669727280840863142947098183060889463285097398032279748099871015107336306034634460660872492957590658879016047322310228155430985794644795573230670812366337472004063069171887934409343926419378695182387376240830614824144489473623292486777962346755289903862248269296707930279263699150185723416932539701080629321605900756411522072725349)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3248480403915305045320213468162,233962301564917945138872986736766784515,348928272010818129802198241841128772613,329669314529127008725411999445253886983,204715715527663444600999124053932512266,3248480404358008888690196354060,314022017110887541573550979731320352063471169164092757497138602410436179463877214834321423127472457085514266676663311,397739251164516792961963026,18323802804206932485701013798395965452785304807722087206546702446424417037908503870700366684328980,2814859607507293618933214021940750292456472,2991152096374000095274051376153,26611551472501694385977413647635483,1229689590350341660040091338947847229144631016350347584254576227924728775738767343882572769680057371300895,233962301535207383458027994200604152864,52093929536524157817892,147926214596234821213610606637350577073480672521933018344613307857667921511540777861013199116814095397,138253991962742876746046859520825103399,150108592572063190922862705036459748989217217156501834320883478989211143418791731428690103031096775721,147921341847280178998490202809342127623864047725608621884457708382801190419592355505466589854073721899,19148843016445345784024781799429166,271177440806128794813758718816857887791,265862476172049973448723401007897777200,43244315818292582022928887360525361,2814898825899734948486219871193763530478643,26449272401930184010181749831210036,236968727547448260767086522290024252662352056466834517009813836857,28559851264039846780347651235779643,233962301555014424824607943530302182460,180791640716103037802978328794078909503,26611551483382321910427464744834112,2024940592959130010224006184342430766691500910812461605246665146442695230800227713351667520579,233962301564917944400877120798183134276,28559851264043978941085557385892935,36348603640774365979214356245156937,269408099157023010857464874322448136472502234062623819,36348613544294975266037752501408844,2308629782487614741473922008970908514128974,3307889435804919377075757356112,312389269503781738784198393634795230290,285803329829580036330057194135986017364,36347989618887069809970807240135766,676054403537711631477921791634724503132382962955551771726758427798631992805494629594873673517145727854793748866241626,37484418636611283793597867063972955,204715715923878005484186006542571312220,25962752096817538851017280993006686,200727545634048443732645679314963469408,36348613544293647100473241506714722,281815159094115033863545688613008446568,281811264772427466086040704641112740970,38332765760606389352187146397775508365968323778721787282018824993909641582750570916424917495289776019046603527275,19914371984280752450276400072592597764486571597561891083544396689228626163215282312305,904032306555553959089378854991524403604803207920096376,122151212153,36348613544293647100473243922863227,2308629782974481707271758689410057663419516,163707095801495743951940147488657074507309240292479,38332765760606389151938355314198875927634101088650191743479778857263877051540478592548465773040983466787112850561,271180037271499730046202059479529034884,41965017434389698994899431035885241410077246356048445281603365106438444167,291121621264178891503251327662302106761,353584464743682867896637870471059149962,1377018814961397298710094143134070100016189727008232587,30507200271690417996945697166496909,27098388727737259745465289083917455,4437085412451604391172205089939,329669314667782341886993695853505942677,252563705030939839788697532302248219798,25962752089563983933305310782461079,99640555960142467707419937048280584291007287312212905751221402,1287211732447319390403899406894977692659990164380325022,329669314529129430709572300759698511007,1481004571746694988077252312197259619046560,4277165382598644992544758959973945744197718850692577230365622286465168792853810222495150829310698610487247923084873798820,329669314667782337606862684192157209768,354245183993957794326849152608494523562,180789044280397931634582743388680098988,2047303554053635309039967933707229289092269,43484089617517742749910672974078077134029203805361,180786690887050145888953636101090940083,37321971167507476194809173950993589,18724300373442103126150080368302756474273311905663959600911772747891083236492373973829672075629751,348267877318712142683245419468543038649,212690516010925636152086164764332397754,84329853010419868308397573272143205466210971824960777746384845508987521958490714714496012104875901761795959919806,2308629782568744379888528690664498496017600,38332820851609453471563334892712835267020769001427272532494546517086058135046327329459575527731952809887502800065,265862476172014913714006429475520648387,354245183993957793293813470082250151110,233962301564917944991317048532981880009,455767690506018993347859660,2703702151933648721566110946509,40242836246227044608562604036068558,214361797373410381693634315522087453576162586495571498279060177351442432281734308983575762,14185327922110169201060659242692458230742564783681624174712888996696525563555826954234908333151444,249914984625687904230979170984479331541,312388539099347892855931011531362997462,36348613544294680064089377620137176,271180037271499730046202059476307809499,271180037271510610378578591138880165084,35537218124944732582975341588059357,2177924134394696958790757577728824579724511,36347989616469513300632327317918946,22068687851210498055109441380160740,249914984625692740376979434488279635173,1137511577891686624730932940520992638815472457087587558,180786690887019922300471196623978009831,233962301564954213651331188547771995368,249914984625692740376979487264837768425,36348603698803543262561294213354730,233962301564951795799655915099240568043,19983809010063978008470333803460376989959361800,22124778550444591446594294754788921208657581321,271179956122054274515806374113321948427,22124778550444591446594293426587290517248578835,36348613544294975410161736666748182,36348613619248819020206103096759686,4437086614293820249295156974984,200727545010123036122355527548980893065,28559851261621995177147189905331595,26286993318060046896767398479762828,8511596061657441118819241153698505863917923465799900668998449461398970295075463607845493296698790,4679292695386522088829292933676042144089500007183140650792330114775866071641782580677942003650877195867493799,180786690877146625427060645504041391528,204715715923878001794837172006498735529,233962301564954213651349200745378911659,904040344814216246511890287541567807235314452946589102,291121621264178891503251301274023040432,281815158975264327168581900466495165882,10397371725858294770925013458638781498263154702796112664031,180786690877146625574670626888589120993,40242836246230291289558373325346274,3169272790188170816862733473252,8511596061657441118819238945085741833566751637440353470422804956892785049819759742236627671553514,271180036964461581656105927390750479852,1287211732447319389738636352083324209726735972291581421,281811021314183953288591506789509633518,3169243775968373949579543352818,34401264523347253393620483181909492,2896650335486922270927977336381814061733365,119857585710319015125355296985217002404918193133046,271180036964461581656322212317681587703,25962722379007763540757770020623865,340166982891314130331357034441772595553730277724197266490219546478575822116351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6519317439370437660318689070134416228509195063074591931799288141774509618020810454096565174200636112293083891442165456394120410509201638185129225564658843239050428932542039036986977860573794502838439690460009764839266380676863215086624498725748213317113458008360611276180297407795552281838544725596414386484927801449083421034224504529544961540711776839812829276317389646164186079215756172300917973285289760252940439144746154259674023659524582147979005720250117279359616149221149402820544121956937945873483588627409634387975767576530698353763345101745560921219227948535824021188735033533536006509364333446058046163716165274856063293227625681774771452885607543351947145015392464634764120290740952141168973691208625502052780060854213212055782849518221437209596534215018484941069326030276099573342104725512563632765942655719512772962312658700447488621512250369324370692483966513262005871113797055821504787891791817768660996210922882574583667444286660808228376791710643375541907513397767976618216714958266809547860277959758401299043754291972556292669850033823001529315367706490427927262054930635328847392645333546001649711269247362250645387762772975924169899857947470979509537466938703199551640038860281885196075699524441729195403809097078305469448398446156693396668229900907425045599159201499896543643622368589220991435013603682977090260828365522088182742517403891396462610942121312330667365557851053118941749390280554983006741090761309298130405639823587302774241592337027746060964919387403678043943075879512781358379090617423697989835535674886723151430722559121450395304231100703982836766361284737054486355623903369997385239573377354088348302366094269033073846143354463696912046960196851960231092444802215629332482068214645690884589346736912693671562771437039297721924954166630272483589907591873973280840087714100132916146016321401545330481126639965036355806519752397542285484991432510621328721076107470119795459449278304782394732837093564047367561161206001807282101202455293987825422890252044263604867959425900236950819194143656931321864596087196412362238802584031817522314988717856496649522104495323426382768284692091853648633668454965486170971543347197587356558227949574978072775551843113664048009042289356924074185464442004705786943527179903076510786703587183743880256747690881826238097840146915625063002775437777497711601905118445723213783565050226716278101370152617661060686434767787514443916489442662446382998044576398922873890837739059741830248066238361354848602482158755895872514526157503132695197272233765499993853762347595754160052867704363436093421949140946281148154291024860363799492687735049931530308501353102907605681274243635319500342717975028587533124693790896585719856270698745107858254950790574885144414626747400744786872311548444586054825519118337362081065925783214119818522455229175132163651436645200906875111195324360844434021465675593351516805551652041477855792424086267730275106723236635591553148694668321434608841824392003390122848575322403345387901408897601224139134823997973741949914220801793801647791804033965526236331563980827915165511052407748492432178357909147748363624111833668804726018859399297815691946452315861399724361990153349661982261912608569275360286298732890617920087446380761833201071792737103491521493541574557173822465518990171364597866259743019354697101762399991719308336644697661507813796894531982607942847509326395774081677973584081406408308711851748878960466048833866694976)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249914984625687902164655577962431288893,30830530399281401352353118770599487,25962722349988821341376621411341888,265862394705648344612942549387177367108,2943916169519694873247561717574021342166095430,38332765794205294948896292913901106575662806536722705702727118917960734275037009527436010388406693614585754261063,281811183622980802515359192178484319816,33103002145452433817909320525551252,281811183563557262187635827371307964065,271180036974392908297564157524103141026,33103021987555305858152680596969124,69726994937097757645367205438142316217443399620602308356106537747262496488546485952427396491615770290,249914984556357215335738345605862004403,2341300879343272075559443289259857728181940,233962301564917945434038904113993881269,28559851265248772599962280142050999,204715716399240931513455381269547980473,133425567418,1211771632412919226356906773502841055029071902725472090429118092963342860029844940316471816866639386875579,218001829662727834746766376423557011132,85178064444127090759227918082405688099050111331610770401400510,2177924133907869592566920800272141586536127,343610791803286033674377261040223229633,23059329904700641910780984190823566856069158594,4640294272155830270119013755569006972033655177921987240770378946631504350802775855023025991844806116343777472323258521288,4536115777825355249546074101449,247185130976456300075889543899777629055719228211033692200071166343864278305144930012600010,27422946905149826026989546490664652,21905774902143333542426947486848717,23853123972658047144816119916893902,36835133924360283479665662222243535,36672854840491326993900825301063376,40242687689799242252896064964662994,4437010451524300507314308257491,4437086614293658086721343985364,5159836853209985630387390551765,30507200268063640285865039963526870,36348613619248818930112118437975767,32453915507237153225034192329905880,5427395123654208079483262867161,5397655544949697129464526444250,5348137943378281918468561475291,5516497788721093635854842369756,5159874335076400882013458011869,5556114288125048972284382123742,5437269626206829298261298419423,24502874092334789106400322591856352,28559851265248772599960081120138977,28559851261621995051026607250609890,3248480405686318590380841637603,281815159094115033715935707226313070308,28559851265248772509870494774728421,32453905642403350847580440816522982,34400779244806634040597222914266855,36348613544294975211994556972963560,30507200268063640285884827950683881,265862475855098636879760462186579236586,19983776343617473274591194992452153018038884075,15903310803448929840574241018222316,19983776327666737325172204517606521071232882413,19983776342956023431629691417193557049031792366,4679292696206841308348526831691979220984491042787802421990322015581075566607233309012584724272914279709120239,180786690887050145741343654714395563760,265862476172011286936547585587996530417,204715715923878000761675388690687989490,180786690877146625427060645501893744371,38332765760606389352240109830483441413997945454601166686662427049862900598305056227186455277814875452159987652340,1377018814961397311337922372282001047773227418799970037,5308116408388396331776202835703656451886126838,12163153803728328577565910284213934884717501319787528328951,81323718504469361776699038108252854071170098162358128311879513066887796043674918825066162219659680841571015694073,4679292695386522137718157519259705611080117648769548507734276220454618049518984343519262608111606773277890299,10293792991285212630387384720099922601578624184589544621886864463057188248006139725008007203374945889830409981,904032306555553959089378864881746533872071292051986174,904032306555553959086863776766251526758219632680900351,447606166683197760683615782468577704922341420401486074406953391872,48552154674371923908354,211377857954951661840702022033206528535559849590787411974417393490083475299659108730377987,55635704398676391728900,330041766593454182076880645,26773830569670458128924066040616710,4728297049179121278206568344148675895746467591,38332820851609453471563334893259366526574662082895381259245086179285473504589438624442621618350966643585095669512,82526172306849564389394749955410631834602768360195216931822710963199379457754046483006856443338306278879773431561,41965017434389698994899431035885241410077246356043609283158967218520299274,2430953611362396539340380868236401094297677196968004233141626540062892783187367691,81323718504469361609812813790708802954880174984744219968684509408095656983754351405269315735409117701138146236172,21905774932368840270103697900541709,135891462860980576122098735979147248423093193123057770116876744337069774994043327439438078174017197840,329669314529129429675545782333893777170,99641144959244673153506194373277992259805257353896357239625495,329669233399483757972621903178487043865,388070205934956382462777116,33103021952493062383989320865027870,26611551472500956498200064340236063,265865153430275555696502343447651555105,200727544980378624075911516424575162148,249914984625687903788257317617523234598,1211771632412919226355631815524687097323090813256707108881364784603930657185853555376278933718040752264999,13069936163378012648173929256507739841480794166447669614376,122050105807928846778535973530233553192811432613683,92608436581651423226659007976780499443167662183977589790480298,249914984595977341221968587545823057836,92609025056943402746692798003242167924837166234338617414293425,567673484587659574785013825250400727049426991452722817170103431193167694796711943085371105516606413981386243125123047,101210298344,567673484587659574785013825250400727049426991452722817170103431193167694796711943085371105516606414107487032691496952,8458994099313908439651338492294472039946856949185203323234334463345728624899684348676637689435133750221576190,200727544940764542966389329014498465791]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17318867690417238170840207301596557956401032987806331104866260042564503829613806991958293592429774096914702804740114377726222257970171601208142260583216453558081238626899017854628105474926251972574924315833019273188539826892664983788306934824582724755071750686881101393792614374718182384452558548043537994453854690222412180588406100582939222961195359341341500124870504364174770520049917448550324609023159829148393812636137260382064143278494424073673444220377166746598926793893040565658910640201266861889914600412530979363018153483380831401407441091961220067327845897089146780763806291003546954061218423884675826602439766370875828731453717745450903072953554446865515968849655168703249282847472692122139620013115074231714722311860163344825519264747609237471397097374042865235416382640314726155508577323694020384277969773151564183383826712340284007442067392716799307839248512553701107553502226237115809782383702211026236694781993076867631289176590156014702602049763114954263738904764819145040537391745266788782816582725096640738796728601754700927315689877507984433913888085276670986448843121766566932606934336762541869399697986982396928655404443649797529420192886431657100358006915647715977323270837333452959685612511181920702051405528458183368710472529667518695836484656449648837699314930844291310049719846912081311227588184309800882286254342399920686991562119042832574643924814987422827596561682125943112683182768298584107672009562924338282586954732265032559929889974074746988518213427443274330575246273388986029959087288569674328896828533686342197750626854354460755257689717576026531137830650905224183992435606391614376465175522898371581677097890770591186017466716114771903800104466839133484375726980755728663963954866068995895763981210692677162205401261249254968361104347239534634968427242953527342566465558843493711193690096795896783878459040080538202083601410628557291605676283331651201641346338183227527420311125680911209346042040393822303416297576069665994494777408239158889711168221294182728480784367230985930649124661823192948229853182469070628748123827512930857106722591625301360996576086865035765277376433350199752209460405500432307874684808565948099790034166521252082949159560894568805015485696408697929190983239523343411707353586568494609217832732717665961515744485173685089384624609911728555548725321643226309246644043080179136619451320010256196838360928007398306950495549812757231424821566486408271718598510192340145237952261377521260904496442752845078687533318713228416326869800507630722005620474246093550986491329196893512147566810472862684099783003476751836102627903531501871959627744542384111248128623676117231927730995666782587968021154065650567814067195626638782413546397576015828736344048386121167124901390479338356627707468974971856873871420703122997643322599615897734124318901519355364692749832215180161521757078149279206295031700038169306503571209799637310822058534485052194935027615523255394260288619632595214283325602739616785197608607917361266002609747526998897916906835495404324754431811288929693315433921247663701993731030854006160228453427969612416248331022250198772763122315621600808027444934382300455760474899254548259549014279716558431543783519022852004727803225454887594631647884355122496316)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [999834466600130817667909504981141722675341968474740779,26611551490636024402067829469485222,81323718504469361776699038108252920767413498856486692288766878071122719527186086234031048947228069399533688297734,249914984625687902164601508378623777031,101210691848,180786690887057399443330880924664699145,30507200271690417996972081419131147,249914984625692740377231636070634526989,1595404420911676969007388216165292910117578776242133262,8458994099313908439651336428030901116011657042808981678854642436219482646293452764790216124315231675876481312,2308595886605814757216916190020372488526113,2703749302401941072917420939555,23059569502703561583224357057891538744301951280,40242826342706435105553232332069170,212690515951490011878973055487181855027,4679299420362381972530396700105755474554984048915305519800747950518095123431061157995884660898017079044708660,8458994099313908439651336428030901116011481793282216072190879297662735957630770486795794815116767339250555189,44708025664205779625575577853901895694974418808542210946872069132577247277888689206601590184575250746107325710375300561475896,306411555902646015009340804441276094782,101210102079,1547629772467370405609456087153856917582003151761545540,229281494465703980958295782966492078812102806782329174372214463175710536412693728493410633,1032592053038715261364590746669303817018827735005790286405599905524683548243610474078001671079729450555731,567673484587659574785013743766971834348718454776549023314536246867688880007689785442008974923732067242142763382315352,20562234534143349747809524022495696761020422492,36835133924360283479665671080614247,15386820629815681122397908401081755492475637303810965009457073865101930707816027108922632051988848,30587656456207540468283548956760498,571203542524704830628966156804478353938859185945295621413701251842197780035392004236971633311428236122552,567673484587659578065990163113457939006429945979660564284237570752391004945754836160534018822075096190624793461103075,1032592053038715261364590746675636528236761041190162108341754225628053891047222103849593917291866628397545,14011813002780625354237425550658240495973187224886448448312729706602125228543804392397096217869953477018318550911829737169678632882043117670076881407]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 49329267290389959645290346780040432035221204696770714505671115316360345008310585486920594039520132699228557479704449136406986745374364791676577665232188099832949947598831894596303881977058442053023167199003717222525182505133512517642668887564811918523731796064254408794062832400592025005354086114653026877024454027650951800058356896824931805508662518522466623243463643375928654047079157664663021487086472439472805303194283761175464107023940830311464663722978841422058567653498971570141782938955002224169482041417916074583985413825950513531490406093526688492883940199528514744748139773629046747099108141997767970326129646648851123552888217033017571938331775906942375975549379394568869651026351833678439117622758313646306776959332225969751916447802986768527768545596864314448452961864237557953129134621445798221211809255102447567810762372631887648830993321623604625148499713413480698427994748427631286884822501117988418939232801621351173629467999081004716968398735840895356672499198972887837371855416810176371571531592900264235287644984987176041944523384324867099843391952059238817210531733677902842617294719548653932161337748567639170191481583349847249864986527239051574120524789853959824120689075168871588207112532189385817337557454034582695199846876533771130098245367488064081195280396717099969909502908254016449713671258038634278878679914045509705512727361970230680608354217122576857210229370045675134701148293957760684163640430983396041594110478976701365112798144018643227710490786126451658097664801944005464074827359990250012944023956820665146162020846162068386754375982462991018069553537897028945313443379162203596922695702802987305975816323171701533900962186479167666714402103512227221638062735845444460916135276988623520824147805067566006360298119475708891860973881049041870860957501639019736556515638216619841791185179355767029379739306966506340583920534573309774448937277612735468018445176902209569367113219997122073359550153453582979597695196778494787561641119194138368450614356968814493090026041719490981031164251654313936184925916546503865391225522160539465342078738385058367889667730422364974099904667238631507652427627984521358849751675168935114718817547244548582439716477709871261198039424706971721296076764406638310224636395710220937130589842588535868851986913839828902113290325178607638636605098766158045304098122398952355592806905734568496232445439154102714359156413119554553224063987302252332325431753457989765927232839870853454708796568948393533503731328683107792615871047327919648241058641325666924151107268922256175485692517552599620662396195543202614933708492474972332584331060573953905779161831344843210794019671874283278062448110750471091387715487163753322805267319151419188856269149092374230352887869742691478368119161748136774656014510511100439550821880578764628736932991481543196116405373573884926053183185792419886768121894292398682431107266197169096077399462267285)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4679299420362381972532385385967365800583270895829992232957018943509517119819016562919248867875519725735877196,218001829662727834747757170540064905809,271179956122054274810954279288916679442,2852991839125254902354366276260814469274389,1379961914418213112502532036756560282132802368670702367,2896563935017990779398043879188531699063584,106870600178746003567644729227627030779574972110519428736686881,213361214672272028830883651448152529704,13045727560882080535408572310747863774655371362589943602027,4679299420362849231924180227408115673133487297249802664362277064110256281877922757968821965583305318972103632,4679299420362381972536364943193090206805932289500176549699103611626650912884420124549191236313041741088398289,571203542524761874104784257102190281129170205136318209081236978499653187842651573736665886458827686124498,4679299420362849231924180227156148466904280435085215316795262337719526199119942002578859975735060665060137939,566442171894022247309630215264622278135761085788813842047332046392281620998405922418005763086975731739510649248652244,4640294272155830270119013755617898819405101302712282869585692903421780194987663109124598005413172626495079628471913257941,4679299420362381972535369932692177772360991787532926903606543134006361567289042568760677104210361305524181974,4679299420362648983139562520641442600895714023244255312181150358352209189894065362237153280344197079763098583,571203542524704830628966156804478353884926128574535772176029981914698059884077853504965419710314226752472,571203542524704830628966156806287826296915135465432675145317653615298124675828325192620213186741481348057,4640294272155830270119013755617895835465682843992429937292204022496739592250758325038293362629311267538097553271660059610,4640294272155830270119013755617898819769351720004607070383092010951189989983114391446874165647887453321124181947889851355,571203542524745576822327108393926849252898433817388117133175349414952663838128784899948785740111467879388,4679299420362381972526417507130448360877406308852230382875813469699948947209730995196530953911369325229480925,610769428864966040251600199809976319332744447348398229525422750394945331770158217616266334168612712150225038956665822,4035079456979211080617131410377213184578990325856014788460184395601752020617321804244372366658706813045040018335220210655,5003423161261801801741108836843326010037980101808923282678045214072762500111456489244891978816513102487373768658599910368,566442171894022251137419124325976365135240297839334087100116570721239843661544481333746294648861909791523541086215137,4640294272155830270119013755589380316100668914796848830745360716696469432471791283937968199356926115124437468061322288098,566442171894022247309630215264621913833468937486295389098464715698594442828858647011638555682471908059412091193367523,4035079456979211049259884233502754324556114338093804671304338606209535939903567524916472212686750639790052672806253075428,492563410275782598786606962097504190009286777687391811953960964191193994889706150393027985795097219108246494818442213,610769579245090014636780094726503916238170885853680770329028869656194860949815433764230636871368238713021053513341926,38332820851611093876219894542422813536046288868754802079950275656500874836755758970474103171539401958155826076647,22478475410929719332306317416314324335837476365284517841171931449145039771109700417627584823077745390395110699540781381819368,311421651565644003049733279356649032000758174411498925079429351781548601525896373643286132797676737288811524414204870388604836841,4640294272155830270119013755617898322081864892925640714203444756600940094531512311776880564949195733335582615938537724906,4660468099328384247955190108512928417491705030678189428830120168228531191202621196345926394517639973444432620389545384939,610769579245090014636780094726503916230760192142492533821920326615638834847206154745629640772842953336514613216386028,612000741558603367726616764421872485667325489675318932215446328175277977969146332360707124260670040019201302213008365,33055370911573697172415540513910271101143904769944545408627384021509911342186411041058964863128045231908295436863399746706414,38096901110374827405922342673390178980597130008637680281339476722820141426529908552492400049960325400859677469063743656795119,9101173711791128519940868682156030703420915386380357354161143092072181569766642702603143712975387353361259504,348295136550352509404691742079052192755,1032592053138904838824626028812365858888120336094020516624863195515470697952974912938939796767183512640500,102285482997,102286269430,24989711416489013764852949767592952,2052702877929124645903210152585007542148091,7023916908380246021097658056188460437984309199617061347419113201441791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1116249933118282974517063974176163181526165486645978265514726014349803328731332371968398249169613970765926529135367612448529160756008506814863748407894735856642858457855619892640008827829505790660749470012701173755457812259054750071748114774337355463404065306573680441809890116477798606438067789507178046679578601613668988037359429675719113596466665251980800844470698242043212758919650855216147478098081209057057333696384085255659965606560204220128693845740557842784941624029536047035019487016174251460550995381287604995448034012350062708443241483271538137860172813264958543905961708982383678931523449245542782924504199961878954329643931521356453606833866098710868558406493148534218174081602783845945504621686749267296088045709912143003490670109502427205669780901981289045683130676920620099316008234897866743301404990922171917082188716003369256904699358099022193268449932834108029753050419582297518872810221824837353058944015251758690743721687786988569206900157049149954295243109349086706047912254164553334370160101814047574519271845815773103869847254793924960707132730596220974404847819607522388817721120912211480125889433914914635288901110790552127627253456533255178051876124177022101330006511373028365402339062269618337969581467812888465018213319739635818777669787444775240847691608831727958399728400001958900366718075420562336796474759468305518730436225934163264974470100059629058579808841563871461955769177682054978226262985013769603355737266619129532708202314137203169523914117604670111424551862622294896626175195005726427628544042361503229133922696180458935523404264266779914549883084456211030634702835721755939826987113158354305991288752963020022393270463199309790971657878262324103018769427756876314343277897767330589443231898364720065589372957707095651938233281629928640467188821721567480124760176795446422167747485177707280789784627900901997738958006354156167115192534588926556282795452647168786292087060950978587061545187665411937347992458465606450841885330841491608212530076131164824446257331372903954298160188868599629225593162613225146078505699683445913621456887166200073766558381344223505249545831780410371114080190408262571900063306127893028647332597702739784761011906252175589318144169631499745185050254725257533030470315204741608991783318694397865406901386673026122291928077682880129108657000689487299386225572510504832392677262275584774427035282035473292490043812542189008962400606119504922758309919834083030340215911963691521561916564791850498598844881537864457994111178851973574693736025764522869896889155717700928598942152618621325081395585524596831104096594703987598302163894942553661442591692960588922387051378662148717822536696768767783263081832477882441517327891818019936520092556863688131055881635162518636951615948782338575388825651056685959147466138449857798672109279796054606796019266044817607723222742742563757798534635231522192394460875130887334857474061668497874298884289471156507211817645140489657812923511540810860)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [281815159004974887521045105129060310020,1481004571746467187767210688394810408147992,281811021304280432974074240026029595674,45367538330292077071016395893336201737179410302398066754955601114633180156520348167893944291726614724833876830278715185404955,5538029581334482064333055738825697578449893035112881547457439413826642851529795340676015757281551446483918026775443119132,5003423161261801801739468231913520897538606755099600730839360787964386766718146102151666810163672225202443897194592443421,12163225703032797015808861617732748542942081257566648048671,126048834599452546553294767975904553934398343249154735276004348899396395113097558507952888340182834208,249914984625695158228618696741105605665,30830530399284353119661683441015842,30830500683885788332508126117272612,271179955834848555524960163888471219237,30830500683885788332508122896047142,3169272794910591327533938547752,27422996422752135257797150006942763,877108569188086326858592593098039994441630826592665193215326002221,99752125782009489842670684273282452564096319593522,38178554669698123759248917368937958489930776118433094327881999045979579211216089499160402496442302607052204828124024206892083,610769428864966040251399930653504086955091352858915423983596438532629126850962554742525237876213692617827916487695531,2814859607345034342104000622520375800077573,850780496270947030184113091622970377538553910440664842034571484423,5003424393175777399904502702885737933497221966914950980683376487535505553871194548070094790221231625232374173903758662949,4437085405367838472092169280818,610769428864966040251399930653505968937816397716324407656541187126347853892430319684036326905163770357899213739760947,3941850151993125098955074542902,1412918410965138378109430670095694985932200525997808951,172475391963517868015794307432506072044084543626552,8458994099313908439651336428030901116011549203022313076295463767713108760807266740614041852728109776765033789,329669233399488593970904145081876880721,8458994099313908464097263209912165935740668716931710957476590969219066102621090443030004653599740079923895767,8458994099313908439651336428030901116011549203022313076295463767936127115785451984797168779298823646375681517,8458994099313908439651337642228614196917816856046010327054728066943813720074922446153477643385135713050795511,270012581411317721358985392755485876911954297472242846960729992416971316052975362391162070330749985857164571163481143759366166540388291951897495456947301429931059801104593291681279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 75928541903717289563455597601063565152622367220298857725281680149145028501982513996209529832832350712032963384839036759134246984395965459231816079107473398584818127086222092237295777878795538364808149311944725223600889029220247599216631161619258268570005525315811762383467740027588145020006067705694695795255779891829666911065861888127266089066477278139795977330859947757752286615635573357395093162136440597676922299729306415638533253297987476180634070246353108321813727253479227601180112652112261681575037861232320317791670583584334833027813538604948660183709126705379786176183341065107427343877820797942865536523722437271418764206839229922102512699380865094662244879146687290645734185382142568920561590590536939706421484400207529380666555933814051659444528395806834922167657308703347047920871712607079500891866764162118452038310584693278127787768615803906826742651242779130769768833139729037711861480484104342484800814344849262108023717245536619927666897250324939813734478196900423751494583175926570665043097538559913216009923664712501862378581800742505374743275152110142072540188686696898180277007810259511179649455782405197165836197351323488833689257498787405389769474905661881926618833341122106167492750726872956245031293114339418096513998643010328202623970968020842283192001625522507824484436316032600569661293554973244500291217445822219525464978198328592175937658665908615300774688028627764335656843816695629107928644996554269738853701222958031607805388544809862194913676705232877648700802939041397558101180291686259747682550666820788277593837465424695037693500001221255537788703487247549080342477570847069706955050931033171055262764904791355334798253768358386285093267641785649680722740190125579565997597616137123110160170115481413760897704244456595118177371104436818478216887466639824846701453985804470824974865631713361157373060281408061514333176389360263636506203539312547399789879394476924256133096212935658341457526020676961421554331005621932924059108717768124535941394426694357239306424624506593173724876294454047211822829369301278489806565583961851908362996553976370274268840521153894563991451954396315665895800054391238033659500144406729645374757389700065436262510565314242115867965045429084755036398391209268156296019228668902624836606613562121330471772522673862216251772254040910183627207571008862951713923942921486419646497891633840716654313366867914310541455385044037785323207068491206206866091507506283932205020986125240525740832676709748171189385536740998515108385306919654501479395169869503522912500494554430573200900137792514904041002179956329498766965002772478011703778731229185382133703289403705464703870992868418824516872462630183323428544720953876949096839667901137130598933376534841522419484112828982099506528305230161524884724385010209225575994840995428044034646349584023500541628759762564071843300777806877525222489579459998648287278178575346815766487646858188403485318505)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2700650360008570948939381839642366060174880,271180036964486970131641859677476363811,2836646320513669412425570823782266377969189,107066489577455947733575308234805715739897082639289666769100332,4035079456979211080617131410377213184275433482820322748440064103411814323391184601141813672454681399264562054091098922543,36348603698803543136440712900681267,8029210258143395572575752797456063657709018682,147921341859512838826809254303935758357196782172193228600431368396295414602874159944553266594241945148,38332820851608633119013825057829687739833775873046195575328706249370533133519878925685673005069402915371887992381,314022468416398081033993376095010347465081431976241152787915347528154991264333422881997669558450482388960184727871038,314022468416398081033993424986857718911206222271869968101872137803999176151587524454011237924960633691116333382606399,314022468416398081033993424983873779492747502418937674612991212763396439246803438149368454063601676709041133129408064,314022468416398081033993424986858083161623514596070765500979667213794171602869846730171472639787459735669809359199809,38332820851612460907922886411916687219045826393291248359853035207593196272078794666217234891247454928263725555266,314022468416398081033993396468354414478818306837831127769685412493236660279762337824205181678449263048955922791636547,38332820851608633119013825057465385447685473354593246707998012562192363586244472558478268501245722816813832707652,37848026685302999423092660892561399986432548003899547588383255492497621944277305789007112153249514202159901937867692968091205,314022468416398081033993424986360395674796435629714585853725316963898720000790176736570773948067474194103800007073350,124408396555862800811663672277472084918359226711517602955982140396902816436863715264251191833277865545,690804904331509575560394800723400175643601221405222657381593544613011687901865176716631657044251320825497306284531279,31402730989598075583295807605293570260745262999272927438882411036624480476267403815130160301083829531310048859868536716238420,34400878286054996354726196572102235,40288013329350044786268,281815158995071367797147947480680504928,84326770548279977485399755947680685497036578504388849248172370786958211217642297929482052604303766218078326726242,314022468416398081033993424986358999351874708561400447441790373494502088454741365362780363875117062315006020796128867,28477394470477356009708587325922916,44715231907040337174123,3733735970368301969457898135149,190364379786527528689797573576860951731489330011760,4660468099328384247955190108512928415973965303187012926426317423688565273363690824241320631642734035020273636443397660274,36672854840491326993900829864468083,36347989615260735199092076455140981,36348603698803543172465110799097462,44542449573744375997458735486312055,14986323062073755089907895348154676837846110072863809973354560635519848960523607978673344750919288,45600675622578395651709,69726994937097757645382053964777508180494730446689416349775718800251913216173847258816782187433664129,850780496270947030184693009000118460968403774504092543313112047236,224649511362296791319855811398226517637,30587993181949348858080554236780169,329669233399488597660252964229349908108,1484768762577240275642494071526380411887058966063521421,204715715834702797636837746145348460176,5486560503535783591158812091441884316251037329,47371563053654512606866,26044713632156326664020482336890517,312389269266093624316066273632409296534,34401353679209778997006357381783197,135891462860973613414441440560195210114421615684044478458846356491077009542405506676587689726575746718,38332820851612460907922880442277276962586728067680125367044748369615644700899010024595633564675354627357272022688,33103031854804450847416890883317410,348932491296809660466281005539713425060,1256566527256475310566780661136055982885523723201400099579364566623206494609456774283896483583472894582437,338973910638288843731310175021873176230,16815741970008914239983920435246957495251476138,60277676143728018509414377287847343987128710681139245169731633426861054120165186053764369469076616664179724623534,223313615628786541252431195988730228697970797209923757192988528935519303227959909743173298,28639960803589584651125666280906421,40242826342711010024190883635961527,1796764677529046765308267771348390355508920,5618724890024697957759803046109399083419502283018062135781219901667262431355112419653218380785107211168978572375647952570,73524821064174516113362475346274931413321849449878716512935613,74556815046992924835355596244586602157210735617599389889617569161351966592172989218046012197087728406375233068734,30507200415553623602797892219870911,28559851261625537006045940329488064,25962722379003040958084526076075713,19473014841702500154664995919535811,2703893177414832305747809312454,28640663982550840784355778821627591,1677031144117637725396971433747280679771848,233962301564946960096413498573700243146,25111423198109535113332885581654124277511383157483258131881677,1496748683559338275923789573420080080966150396565921488,7552964202039888681551870985883288603421395771230087880403,330047521977629370054975188,4496472679249391230081975819989,34400759436557670040780546606636758,74707121772290450161940523000716856160562193563858667323650774681593487854915929678224047913903589744860775685847,40242836246231619833434049112186584,3169281252668854067275066941146,610769579245090014636780115098356681312874402200801196687166429375821402630360796545727311035525245453782226034597595,74556815046992924835375968097351550878933992538005127181945599335449902779792454497786501424243068558062706073308,610769428864966040251399930653505968930405704005136171149432644085791827789821040665435330806638484981392773442805469,30507200268063640538033633747443423,24502874143112625009266541457874656,2069001871613459173593639282677774916886241,25962722379003040994113323095039714,10073617124150165781570527515788127671582886741658235775072976283070074203252698274398454644183254836260740836,999834471996911155712320305232785544656245452922003173,163707095463903068420109254433208756959603638673126,138856393785606277432975212465941412166211096682215,522114914867998656316498896481194548852260601891183743941115830120275306279469772756065552773285647104907771478384361,208792329339271265781301908426023061733767458095054395497949028818676185178615993825704427287187070285906608699878527674162097704588365897450,6369135378870693923989716982692399172167883539141064649039891729148975598771000666514957605202454331261767978748609557729025091843490876099271958253,2060145019191591904061881327342,2060145019929749903983484870383,571203542524717054837395770747352471362662288789441965448523604357749509271701969139854378862951161503472,181448059778648693757498328056246410993,1229689590350362031893645741473501362290997448808988327281001767251864400058267499234545800747674056630002,13144250228509732085025277803941118475626628276869793128179,14604483842678171126063670352781047,38332820851608633119013824560142030463180507686994559121419534459421888190388813610301228672547621799438097424121,33103021987555305858137282870779645,9220451074183046821757665455994304450777031447255215775487,1000036316576575781556095618194017583743683993636531185497207906719502622816412889476249725734340141372837114400143539109169773784824134204759809,348930787247542048227791371861170953986,426761587546799704031469316,204715715834671364975213941032007900933,26611719850481367213785215750381318,290167876592982002906996487,285804709508811731431063030512051756808,1053718575729995875105113833959558941624897860394655498,980554908393378670689491459853,21294430418506025786934206514259845263562551551954648928952078,43811946043037579180002533047443215,169496124042945989665566130117869510417,18912295178802991661134153389917943072250142483,1005715116132581610837901513416656934478832899085523373791002857155485212940251404696458051420513345052437,11574627622626413566241890029462239166208865540612387675927,249914984625687902164655582360477867800,10073995642925972215500299337623167385180342057655968605942589036093535223976489925950093221252895504660012827,5149982904610735908258527518496,282480259840127418054408643319870988073,159526183313526001480518998880649748269,552897732208920642836575718952188629904241561606775840943127560407689683736738012382537857781140059446301111661731634,22392612131991309025996220290670387,523346227561624783427366524437565825785026056890124018198809080603738370312970495663910521662122119974388555743076152,2911754666534079754208972742457,314022468416395841289251218664144160578552148663720337290111119018530923166729975929134197113192903875257214498348859,30587131580520512534162464670555964,30587775312967424449863800934932286,2874769911014090769488044296392327064526655,314022468416398081033993420912786434034665752329346719848146286285686547147065947354690769526713881912790960306233153,233962301564917945138945061925138472770,10147009079861681167419974638749472747444466411374431434964001446699002594271975104129874481695777068954001220,224648781046993419442196457792586489669,23071979834471574045940270734158669912312011570855995885425782227243696102917392113490,16588313337521496608028689168117997088034841448327366520925717981848946793306099836100826636590931,346278497385764905439469392951864598356,271179956122053063819099328406688112469,271180037271510610378578591142101393239,119640662023889903903174775599823691613,189999762744103641826122243552342881194195961356127,16588313337521193043755058662133192840736603812896008073907536377671181151073368892116674967347040,14185327922110169201082370259424448435567171410805852099224894808885509317040492703597527136575329,249914984595977341221968554560474226530,10293795232944333189135712395957107691500557870350091338048931124948427338368021446220823816734740624156237670,4660468099328384254674424335046341049164031872383522263195056659932479795902588499237302008058122809587065100204366733159,11585384216544168157087489155740934973065225696974555638493350119452927882438187046201927689026504964340403203766140942808545782533300072,135891462860973613414441440560195210114421615855695953484115970047546448923995787927737267380446928745,777481973775742582712680237703140892466159871782409774262684350726733934937115338147553811391177674930658187267241637357346163355831218355674987,348932491227475346269392866984326143853,249914984625692740376979460881928429422,517868495881416416483086263335539847914828751211437946,250567915559458273633900463311363874688,36347989618888102827630134586548098,4679292695386522088829292933676042144641693639756635706767607728543495725218210041225352064474584327255072643,1125538959511611326649943728169652744143338671090835333,30830500677841159234456969133727623,30830500677841159234443774994194313,314022468416409279757704314007413182886199277851105194081211490211573219946294995695926674752794378581570158042652554,4040897443360881755720910544780,285804709479109633116561196507926568845,3308021210785310733304895872910,45037010345896952771540438239319816217265207960915926145313276716995977260902192494981349686506757082410081224266203506253724,4679299420362381972512988322716064940392077516972973589983680790028553369095486725492329214501834003901947876,314022468416398081033993420915273110925117567594157097322064978721154660476266406321253128530317483738612539846664165,447606166437992490392351740450328299844841674001001433064397709288,3169243775968500065764688535530,204715715527662235232439632857025093611,16950243382032016258489582540312572082906767343,3044563959822358080436357653823093402034943727816728513659080016361190629204857217276867972335890080888354944059744033416356695220209,16950308711590272831140363584301844052973494259,164843743828635410568976888626287386612,30507200270481491925114095427821557,204715715923878002532706965746575613944,10948041819568668418659565812798846891606825651020347424169588195146505209627900466939683953287167]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 108613566447195446815276127212273984494929370477667247683271988754168563517113332454166823131151343992404396347498954540216846312213148075311066947978717087214279337576978531816576018695487156422514032531123123119177278050130031130602823424393343627849857236271033072290711243278352127351718527138520811237965789657124383512630773787636575605516562539512610468163789207032324692651286137940148424203560162435954272895805230010010356171697924774576250043452194803029176540304819333667890895688706354061259739365252726688789302453410419921019223433437968069611918221156356545723080207957297972542213703997026096097935446027686863990513262226215917684320246173314545118827071694480116085512431421030212223674748033772135598104601794096055873702098146870024884110137423835989047868843397942365914502554857907908746330683118502470904414985094492911639348114470912608748747083111427303510144559908332110707443192018971147361940852429509649375328257425324181634350685123687574446073231912758096443379212537059457385945627925194723052929678774661100240746284140047565308747776891184223006314765234320088687360930345442844500509890084340539732736743638675613328636303313473158955880389874908711549069226935821223495965221846663376585557926737883348048872204871248097492790966392538579632613725425123734968467067022263865023950935602089048148406134408735721087466809638122469423392995393660958656244919591099436752191696621110270541607107311981710985662526096978616013234241223219973847382659370101117130358346361183200048679035690716677485011895266707796466572786649517800840716504041880579048479894748359775987004386258705032246408100917246149349678915324329731773452783853034608090022667359267665747279851702813343003540140370118338984631132337518856866652542463207599204682682363611307249621197839397371979795473234653651805061829224698802860552481516901785565165544234245925402499739932120043891875143447726729721918485008452781097816306747689458219889956607082202621788303107494661113473294291106773108061563785908350128700860154909970182774150562214725712120952130461009024655784144834780723948012462720694990759427017436298294546498497271458795622316914996959147377405877389270466065230278033443054282846813761030999911062097348477844153095936980709815145851186376642556301010052774317586164794599658316295244087726501457384842652980951087911004227685355122186544967095007967666784241139519892720199464804024856447923638971189265821229265719030489628425814427928356144564771684429083502980461977742467701418541414554868825839186038516626679172268554735554420213890468228639087657044740755485832001148645087852773031689799359380372826196951371641289906308002377025980912749279778928226205558189528202027263290342789303909553866644895543486333452060577785367343373621844847242463230930385237381043361268116072201774966936388162227446941281319550984561015453876754514899802485216239512284709412049542537887431509928827547739320684212853210983733521444842582851332593243282917942498767002422213187914857047822537650457931329618125509132083820816995313848284004341936052080034708999693743813171504955895130903093608584228455434506477784120606905847636345554409617531255441567421062893625146474944423274891298297760413540620370354925414531128181033144240472561603250229583396069205962043422076954890342224856828529816374278669834354331430944548204205926429811294332711256350181664041944407218589699298096162268725307833075769141458412146519621610631915878348976158034640294590560889124988872863338129533447753423252927143572818711456401101297863224197304326452711119697449990798444435097108965798332439971764789409237475096520854607240224864281436002743252645055528)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [371650874001752695365766315163951831303093716774502992388920109680990883758944623255240854071518738600037353240747107893393858561,13738239137268529531071750836051649342720483332,32373003811553373743090384714702853,204715715834702797046487874998929104903,380176407275727795746611374063621244163412610817040392,26611719850481367339888204340011020,3763492480381030438511077400591,26611719848063515574542745813032977,25962752060549764190503218990456855,3248480404210452950499029426201,4679292699487951043565944500507485432065654624189664679088510231910895929466916024010090503818744209552285723,2384868321396153479194634822201594236051484,12388506814874555159703278533738622841575092753352670131983737113918884616631030567535056837015308697289769676565617295919521428481452711850465665056,11538982678284483862967939622197728881493325607857247566123561269738637897591402283171248590009860755780139359618849010882487799877566161236615340067,25963197756447100751516811624718374,281811183622982011441178835392545431591,314022017165938229232344444677497111459221038016223130792524145729518850979880181330592762880350169544794639723241512,46276490287378669059729581069979230744244707711694133134262527632246295782540275448278274586355884083966689891186740786470954,371650874001752695365766315163952098317771981315121229389991723293520968489622167266918574195396042292222592016407617079999569963,1252389994361261591570544992900283451416622,26611719851690145459447255248674864,2308601204166844907717575776044281308127298,106870600178746003567579392354559949831107299908980553555189827,32453915510861569230414072198471749,271179956122065155143330810951489036358,551691824140815633600379093780132475738221176915808870091286295957729217130837214747391538782678626884005076488265802,15174172601142539893964021100048589806737652390744500105444741299859243225125045781608427054425608060270485078978119738454874175553249356,875470296023690603337077613609163003635685504832145675377007272016,2341312177781236247344510581603462275342418,297767842768886324823052404841415876691,36348613544294089822331009730650197,855727453299151705431290333532192108031511412372274419098173153366,180786691055417248476049887996368330839,2608810269265688781118967317744457423132746733817864549264316566679858344934613080,12775265998220678804257770508992953493184820728499219538141,343615579333458902830439810956124037342,4679299420362815857126742930945140525798677086341943335014683382861642079401452976100081264116135806904672527,1633829685502908681658145571452377730130921506243531973236342041034715316224650958890640449809,371650874001752695365766315163951831303092721703056517684228847837166959964654830860330422203648347772062342570707869887969206546,5457522664087619583200143747610928721909716665680497249320934001601739005175441890897810366070636191670243732665493725459,30830530399281401442425111318012180,24941067958864757394934641900118799068521988685238637016166538350447582334214372901846538758771816896411596074068065279148493251570409749,1633829685502908681658145571452377730302572981268801586792811480416305597475800536544511631639,674797688934107065143397547011565321944945356952995167725789507206730801656490129237520868897029356075001512259068184,233962301564917945138836955728106529049,13560215024860265596188939523917749492646130808865761534238,951961242320293937931818606475745385885408879213844963721331367389966384578959198014228992786937313075489,2341300877963919657616271256415479780516130,1005715116132581610837901513424798565753331694076243208674426225676418258737054256855482412796069736980771,180786690887019920381739585985157636388,5538217972777835476626891255110820279246740009128624642996143897160883425720107947584982462143211505382251534848880648486,3248500954916242623680628400424,204715715884220399208252957143729348906,10073995642925972252169433710173505280155697393783515100990887321986703869692305941776758830019168376966979884,249914984625687902017081598982059958574,329669233399488591904544549644377825584,22533819497118834564958779571945527888035070859900313803525698353292684605067724693728151456736310268307431852736347797666325455951733042,13462078443581872428636162380511486737112387729880360165686,353595011656118440685056017081438380343,233962301564954213651331188545892688184,4277165382598644992544758959973941765126138112737751628823916543179734265048823628866341276757997202650820784522904314170,26611551483382321892399853842047294,281811264772426257750606972362654228800,314022468416377922509392480482053426745516321728826610628797530396430908068174947994664129591420991979316354595529113,194390913523193410609629905575829828093085175259550,30507200398628219406300124198642111,172635677703364619258145658431838436197980712567542358637188983144259552560855560116016018949421249637596516507103089099542733263,674797688934107065143397547014052848782688437450301517287717326928828098817640722635324562814822384538849186657968592,27423036036832654574369339227611601,3451292826878314586843768040537948212243264898796526396956541595427288,4679299420362715732734432984743839584276949550300529571912221715152905459188576786133425397179221335343210969,4679299420362381972526416050099123751755112635618977053699482634693644732619381196706441705081971742779482586,1350336146500383607416945679576817369358814,1131616168960562089633352838644730879488091185976687815915579957139030221299271036120929406726385089139005101358445861168022933307262236014999906338458133320746694851587649634405268566967723336191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 83118006265190177965878180597960052269154268115103320000819809403147256347143788610404084467032086557481656807019293442709271123879963150170632244846283359695390384437897632482533209286847683350066878651429248768539676513354150073909342632591579586144587682154528863059157701066518887375842468474190690893266969862587252352789160475846358142966638408474378747130142347422023970162331059012581454326240404601497852321501964519921443961904816366629460676080538658093694061002633235457857125888905041723060215446090424787825762822587471403701483881942522649010697049913186998440625460057272250581610974908675253252400494353217076274300322689752104282370294100666241449794416873492021879940979556096289023901193501467245472214110057026556216918872192578663145211863098952442240922135490205698067449427149476604175253436548554977642668098725705639650107453227990246184547906378985800979032708354101395916771788521803016599215678529877060889041455725370220680384361838251000491974568028740585182561063213181963665822367389023650822390396951562576169432267826701496795620263972227405548796657067100105064636707572124598765063706927659187383454867432051259448699057552791098368458933182783415419766063056498434311384400147817041948986664346405887276472277860049870447056881408929356031461773893327377472138251086071741188888435265069106107331191833323556111239777239795712493450295166768646244216685862823082173095085406452188477424525591491693318269173364406504626616356680920742970043091938548289523811082488823228832078021373805209884250027452260480055244749436186950880100492024587307946415889901304138804058521159297001781256560865466376865446351634461088284025007731961278505947826231313188659318094342537599508245576177725857894362721304317020698533159064808582899162611858058112759888803171284703372954405040714892715306101632495932565490268998177446437170828719167161514249127979214462962089204892499694661421835076415941513927085979592923602966305421581525086397834394179789371350421716616258278151229701959806800424900725587633997564496001173243337553325214233757568269864644617178771547447219943656780931173413099000785590169791067367293208843001023541190530880083179068524379840713765938898352939973995153395646888249730611988547775665248368603533257587527572357900075525381065655010045126069075118013787601464392092407168698073150649314129338380738695219383696843889361204780482031875233098049438383985438665480826655375682208236076566793897220175169881033283055636712017257275387280172703938215754631299328101587849203462259542665162767149873473460942914208432104527886775072021943744809464786203569961827465160855465336170351348553195792152130463013368324924169009293368520003017883222711353232390979496644963528656818110240967130379256623692684926873409024043350978684890360503432832940610413617535810884347465747326428409785057093231057121503864428335932251809217086689069631464624610590151858876691772436267646304910986838185789655824069467461012367445239684155790743765420365533798015476324554434957968470066491371057327772135328756535399803267955733247293646358478790)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2923872924840597328651607569360796778832473,32373003811553373743090387130622554,233962301535207383162880075824964313770,571203542524704830628966156804478353925362756360894510414796114485272315629317029503591147890659192578732,291121621264171637800615552318292304557,5659260935813159316767012432846251684076525152954495745880091871738409413316261909687412625169979319456925960369455866543,10294171510061019080614938143572167731496812296617529713694879549923846507477564153515376378276019499861910196,271180036964486971459933571157525799605,233962301555014424824553915727936791222,14986323060580510481949746125534371654941997859935425974170946958016164383190651643776788798218947,281811183622982011441178769421579330244,2572472061267133079830473736945868896040573292768626330217535319715628193109470395835879190968016066500031156938229260998,360836163656687777288747877245428710753616689836542053121786980455152630643055952647291320600890607313069106336397496614345876170,150108592572065677721392302426958332791470784552299837262444623736328468978137042969938473997555573452,8238818232178861574536700050447671491682015938458537989232824105557005166442927676996040217834582173699646161,1829385139231056402127981403994979290461072163325547406854756378759809207737900381819017208545,194765120027594843265860168052009988501529486795494,55637776080893798097639,4446988934242293590981405942508,2836713455209229205919833761944804426293998,4529338222706783407698257009874661702238277351094761773137576134226293685060376156264081161330697860002296150601437913840,67492398958009234485864038608594210521021653470381795797494673241225824962220559941473193607118262868717506503453,1643332912029678093537122084878027135167694210394137389,27259962845310857086478417479093045496453844925127534858411726840885355769633595040677,4446988932028720286939123033000,42270255077785405874425326376231849,8238818232178861574536699989791147085655106966798560217003126758306732003450177053416776220145772523765736389,14986323060580814046232424765806285833947309151524918715136961260759996686662398531262641462158279,34400779243598298606864944455754696,12776226854801488610119259801968285851287942880127812215758,8238818232178861574536697622081900769695011554322061084312067115238180716605081477334434013542678710905316350,8238818232178861574536700050447671491682015936813033431911618063402035983885577172013304352201002310351037439]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1486430713192405569542033704816860120172365641982862374976146548401232430483121237643538722051002000698671233273189370561054672817354582875417809007815265062625188857985755340119908181467822414106803797178881606168332463789068975454912472354374483985025287655337688591914425517635931964872551059810772339276848602197630976956992887774694629535397083392867023050317804548040482466797004762885997318791220992052461583510720095133977525971572524693857022701329460303534909198750932078970900413873201501338689321193548869578305667075473545897643199020735609765917519017109920672685990868538672146665212703892483587811795911843900194695656331538766886804726558793241270709078056475288128969467907227094219719101270400447347586621651778632297848951928473770663261020021478539623669236266761522187583724079764926846264639486637692068585927675771309219889200391963362405670469923732519879974841153356706525063187092784004169393480644769486880710951897952195762188599823284180859302353023398472247300223114833946665892061871990294503244315255264457514152540419641484206765218323530868657716632034922809386213969175941223110894941359539733369531604309762507997730663963425886033843178087902762113926485983624203521004427795370164067287697647113202504265703747247146436705605588073530914356746824235900128356219058268534549124569687132645494767216357991916371453036560918098735503782326781753025336901588682779954669079518320465166166950854496095908865814783689107390877581020047193954040090086243451680854247363018684198644881321100942867850924722863334576025261946638020104265610826065287941833421291313566263393907894566508567454638988385810069311557229822015991060336832174510616792221529249485826363946430234838455870586067025642322163463447339795906662551828542143677043120454735695466289134475020795148740082594086218155813823807068800946448110631002238555221880471156264356133540618255197669816577542477128992432491125537777878872818710569424387020843383008744767062052047924303871183597001806782258785229086688212314444429301177861614966102089355742550613326417160878335411297144465607884030817315416353168216015368823793678484458295762762566168537532887246439441061421064135842225142148330235984435140746277168958640336113528427410467614173330692559863464112199826691370204378692573904431691491355137054600607958813146105982179174731951372562617812177882971498661639550794738838861005964254837815455084636906588630381272270031372303198755198583779172640992473719004643092052846933813271050549896617497550826811927015022670976356483700853703457823280433974550879035362629759050921878583788815002618405888850146355792837853641598875325100899331101973639236581961109333829450406948386902082363949588643541512972724497005052337758037286342612697150768707068347406020154113568938203558285991650816566730457757903700827735019492875366659452537223230919238535424918530858937780068)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [249914984625687902164817711947063206948,1005715116232771188297936773324020554675160101052945270133824750247793366232474446355117385720876083815597,3763488853013401896058120709294,30507200268063640285884836541605206,1005715116232771190784735406652123219834876354116707959998751744683969909958740023346884459343654015837581,90620818252999833098300484683040867039397253490126,1005715116232771188297936721445544527550660590127204722206062880278098232007337383110259969663634233206237,66263893641777280198110,1005715116232771188297936721445544527550660590127204722206063147897943607253827849308623085661032179410399,370207279380390204532986466533078377953,199442100281116782428972848077682828373148901971651066755846258044647647371358307717588450,199442100281116782428972848077682828406075437734488311325786624562120966591941725961430499,2743954517935756754431923512733682169902057921202778808993204363854834530762597429598235347523210649921046064156073108964,492563410275782602614395924118312156320677530011599227243225885914582132281403824356826262525648706906841244871271909,492563410275782598786606966170581253305131605322982671099705500470294302605123445761537012320259470454414605449012710,492563410275782598786606962097504190009291301036841367501811341189886752414319561752934023066772542475246993527645671,60127369418430493015943232677917991944493014854394907526106174585880111014163954340372590581680345004753987675624,82372764762464241350512395875738761978392526375219445815664387936888550926543105024789202561224129715956852303337,22478475410929719332306317416314324335837658490493164003272330148698804476007198143268745961157862747808523721806524253840874,33055370911573696915536971914294278822076443424264647919114413779857265649311057328488900595271847150736900247297004755068395,33055370911573696915536971914294278822076139867418899343901777739173025261845658130120600271962455872025166904363880812750316,33055370911573696915536971914294278822076443424264648140024216770489608126812578951527754335054608549034351157459987137144301,22478475410929719332306317416314324335837658490493164003272330148698804476007198143268745961157862741762566386102477254665710,22478475410929719332306317416314324335837658490493164003272330148698804476007198143268745961157862747808523721810923374093807,22478475410929719332306317416314324335837658490493164003272330148698804476008294403410109010177252935348262071282588247500272,22478475410929719332306317416314324335837658490493164003272330148698804476008294403410109010177252935347524039376859140564465,33055370911573696915536963165191238996955929913720954303975671062776623941859189643780772510696021897786672904722396525733362,492563410275782598786606966170581253305131605323077030913040527709575637157928014468894742325738362458098468084884979,4035079456979211049259884266877551760820334375516018695403857061123595128391191620240843966723211742409698861396984440308,33055370911573696915536971915328905692734378904634166686745769314129172333295453457789875702624740227749974121941549216540149,2743954517935756754431923512733682169902057921202778808993204363854834530397222020265509780281093543933310824451416368630,2743954517935756754431923512733682169902057921202778808993204363854834530762597429598235509832014752112381579365131068919,4035079456979211049259884267007922063305704429757956320706323729954603255475196312385010609434554265647671323229044188664,2743954517935756754431923512733682169902057921202778808993204363854834530397222020265509780281093544671342745576370447865,492563410275782598786606962096509300636159432786185654094284205606638849826055513196613843616975762931425055718090234,2743954517935756754431923512733682169902057921202778808993204363854834530397222020265509780281093544671342730181597046267,2743954517935756754431923512733682169902057921202778808993204363854834530397222020265509780281093544671342730180523304444,3307908781126934531351048037885,669741501052793603087434263608826733372926,3248500958310695756813893379583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17288496701427200853972889070205952289766238281186143738783171526820329239397598582580692130737349390023296750473839118126820436925713149048898068368410406623658265569555790513894235922597237454142307487424426777997055145362775030889734142834739639867586600597480582895459165843216581649103843680930179642260619083990298589557552822960502343411775346997302574206027091372143302219223331189926702082260260932016406494873629424358229390835300385587015535377710717851892936885937278477314582690756005806336490628829990137087032711158467412332351069215010295730192534406353027154435873506316207063181764304917475043145599304780947537998447832182934068118950977390848562134260957210633436103302929801343806879036570304761633680989107234247736037856003783997519196668535951880886195535573535932156245049243308323053196045207796564157886690900947003988441956805860076737798226295656352960583519756344095285033696146496762092841177555528892025062381599668853374010532268951609338026519447263218027792323070538491710483617319894800591524967032294527168309794139129079175995415963830730839877797617606322784904206721927936307604354685190215085851633020043360141033623005733026035792264611103368681004170997407338281337147668697180680853990224193279382369943593928278256209490695455665471248698994626466391797802963546136621326661020804190962853485319946687173197866754493115247917004169200838275990587737955327193958648890659678597647289266824600085138384382943412208172437966572598737273276009494601819966528175182029100805491362316517550394245254282099253819535998582656098267131056866382152568734835316260672318751945735116063680496248175822353809568141050477626310743426003164049946661553105830084082327782375356399178296264337789749606589001895106901685868109829619453449373389247544429461776872772558945739213531630089317789193563896935318651906350284283134015604713999707092521570005846926974092564504034959429856012950050183499590334188970845387526459466374380500409634345584567697128785307293522931505686650316089477814608073033889967840213892059908447451951918004307890533883505805354157150375431647970095046958709530514175747393485231222408867990786522721864855028264740606904479764975037277574182561419310434859814209234718951096623825778878218228611480714139528920668710657603606609837571974472212058215708316563025052263065521394184569024903398273971408489180073011100799801643152141018255223431409869918004312433216373917246124585519153653249940683281153007411277696849880667516872816395081560644794707117879263347508415910775126878207174620596410954534874602524213582692658806995489786134723194148228280683801537478627330341600276730230362872664725499655703922781010301925628180277433445649868405318607679137026777730019540952374716474154841070430592022929084150581607579149853821309710094408453562143087898306184643848093705175898440879598818702624084761504115784976379492919370685578251472768789)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4035079456979211049259884266881625832772966292409533611307906249887209613923038847209125021154553133783540850979860751873,22478475410929719332306317416314324335837658490493164003272330148698804476007198143268745961157862747808523721806523985405442,4287252296636135716218470123648841191658214761088935138941272807015816182812255829768615903010101091937975020711592437251,1677031144686099795063595677013812167091718,2069129481395296976457563914099343244436999,571202722105462773872795959534605155281451979085782553163830525346316732631760729021836104109305586886152,2743954517935756754431923512733682169902057921202778808993204363854834530397222020265509861410731958540118634225738032649,35537307283223929161876976973850122,13720589426028859485766716789366274807032731140670830672231962788253159566313087086532278309199104366777732120518744947165781013733418510,13720589426028859485766716789366274807032731140670830672231962788253159584414039368427370354024328492801534210180925074960919724977923599,1674876638919538511446132420576937842655362688070169759793940770050434519581791915090866357259646703976607684613426075223636066805264,1674876638919538511446132420576937842655362688070169759793940770050434517372203010499554401287217118291525840590063143461186588222993,1125543344016485207068989077390007457364146695949002258,1256566800896525047501918017084607541159867343532097618677240706636340511955064253415485443812085867849235,314022017202640927142831343953348267562893364350185698136983909286641083430400260991160387768919335106155943041279509,101234053484519940934037237459598956171110293419468905571280848127657175739070576227557682603965756326297150303448885089453726893242711123478,829309366145187356131633049269034648953735523692289274439932707861767582550159785022995179247364267157698563354887460388621577059152448517678619,1408567221470273909053703567162808701354165723615386665786567537809892321483325474019927806397688080539567792922222779648741186508491960625505820,8791673227055979310926709432146825351637006105268251150226367378903851427051871268676093775646750940071779827619849554846084823136999049150932821533,7798466497087847939541437095889328801614725152031848436683437223959708370101693916542163953340652893132400159,285804709201802601688288724543343109664,1604522732972379404910312231926406063919266147078841889,287047691676386549395554064420599624938640375645843118255001187233900236507936529593560699900880057911529270140968401468058084898,21294430418506025786934206514259845258726553107556761010808355,11585384216543176512609127725707603878768680569267418597082556901548804558094670918047705980444602456249458292514097503951325100578547236,1592449266742126785812457037646964734266745270385583653,13045140875029374798484305082774357634208591039483286791718,84326752184607094736269407288057012242767806019626447544569978714953322990632449973426392100575949227740171970087,8192297505395308802501442764026537420933275261876576589128867794764874265525299892318824930386101713806379914239643691499903129923321583283669673512,33055370911573696915536971914294278822076443424264647919100933806523690329413723820945390779935028578525629961056452949943854,22478475410929719332306322884574692524099117514259521523258862760744555411607770238583481018131578616944819157045621265901105,238974296841674640561721015583917106086709296377909340967152838261608845153747377954540441657891560782253705654486893924060341860,238974296841674640561721015583917106086709296377909340967152838261608845153747377954540441657891560782253705654486913715269641855,249914985665566000154031639291049518814,233962301564946960096503588171320633055,172635677703381858839301297999257290046752179227019440184690031644388360345734022724956566345347162028664286161305693474997249761,38332820851612460907922876464298499368554508816468708864971973071124488266953523582589213350165094380203925415666,1256566527256495682420335048839418067931290663405177346862137262168679078796016946650292134353628779620083,249914984625687901721933693802707068660,30507200271690417942834323058763509,287712631308642089265247905812459051626714797918554085194061595454859568308384550071954812249400504499579215245333868193878484728,109644454163579957120501001272522393694249572517455643099204928075935367355957465211164637254025062197,2341300877963919657615828588600906279724923,87771946927980010906565443058201130365123286923970896208357455487638290099643161877625445619100395404,45367538330292077071016395894037088782115810754767641318848630184424330319935982434672845938008338653544927215030015533098893,921992700444011990034022906732983217234168572541020046,2582563900555324967578429232056864443911926623470568089947400858071672384816014284039843560877419867291346607063062128527,38483200975586845987713772536171435511209597432574421193192743737516817051736800467549371720503333917766451308432,315254382392007442331351224617311106889051478058160593036330953893053723651328947408443091320693397576748370875230097,2582563900555324967578429232065014577110210206962210494230030957999238660215281218433257884530744965128388004021297850258,314022468416377922510060053852569582220830641344577116741501531024762799173089410198207597282035855443435090314635155,35534340886376417518633026235993479880384809008540557100999952936706857935209511797313510858091835940394873907034927654872980,4277166614963834359059947479854602246156433776405926048151316711456250204150180327476020514922013921176989118284704098197,4277165383049858740739671153233746055269868349474763712775173946397747650079790281348454805121142269078316360457653430166,315254382392007442331351224613829662131210026031177368190023244413007476842946269144063207680765621197806955661469591,315254382392007442331351224615819137202057818761899295882164292478306799171776821151905180945751672208133827151898520,38332820851608633118903815167549975593990057959574342502252774663563940754050796681638547887363402148331898644377,63734730825571101020867692727353290940420633962058256157412760156110244438380338803207959737372789096557999925146,38483200975586845987713772536292778206417096977001747528766824222555276374307533197173364581361257467453294880667,315254382392007442331351224612834712094140341846494422937532860452422957692443054916598602575552527377564269193308060,38332820851612460907922876464298558657723694962500834681488281405698974153265512371051261714345099335461813462941,5003423161261801801739468231913513935498964241143042823217752209178505086992636649046657523980948823404211793028637108126,5003423161261801801739468231913513934952573790197637505408570382626325396081589494925366101143419370697399046198565906335,314022468416409279757704203998020590846155095976867464626422895526033406100102277110154529776412694796980819203303328,315254382392007442331351224616316399730064723350021211897126525083441422747360448489985605803507027364387447864666017,38483200975586845987713772536171361400652988910069281159590354290890125946866774477095126305752575949627969349538,314022468416377922510060053852072198276017972648388268260170121949696510447078342101407094186004891605663644276336547,4337686864567520680967434438427800562384113624563677820811981474255936823047335129209962007663583569930677974387237431204,315254382392007442331351224617311349744898706904499307559343107938471497925023745821666729352982368062207077929559973,40989807751859980655699716532470232269923474457404571519286038091826935103552068530610318978738809342681236249275464524343206,4679299420362381972522437949904723955427794491736105804454252478386783346374219112047951586140206764107343783,38332820851612460907922876464177097387797319766149325661053568137877208070150642044996432287024158778994706196392,2572472061266967941202411927785456062733634304542246963670280975657461546435295791227635916535809844128268053160248059817,4277165383049858729540126188663466150586168641509091870379007489418599715844413455010169953453946230978405565033955305386,38332820851608633118903816162439282025091558404203771534247394727806543203627749002722978224899759209049300772779,38483200975586845987713772535928527789124662348262799772216815471466028659578017819195095028350330313589737498540,315254382392007442331351224614326681803369701441676745036026261175856044755537876351266763842053451220800706577541037,2572472061267133079830474104137917326762678467160997623529333271097752999411447800319252379919210290219530934387034138542,2218308390974355267058193672631512192931369826259110517912258593739241646410652241817701985499662395331221256333396405185786950035376,281815159004974888111431009471082801074,115708831667,42269779694300111129762071652247485,6037059560828392923390310776789610387436644242293846476278688631945945805941637033676160842003061758186596299,21905943300676663765053902180952012,397740284326324299370702800,14947129773277696113568700715525894248384991806595524675042894714371566243358024714864642571359422354913500896173293437464568724543612927]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2833903343671210523606963819766651787263702358512440736840256577741416466205532687142705266897894413062884150693317920729059001104461627654052391459376145783381104192250887283213179338309769323728067974934401664022051057804319420115588357556811014230663611724943252065747299091658642443575204146428443042816603515248609045745833643986615574603637753994149167387740906931056422045435641968210117879088859347561336280182044959905906671432459334321804063903352119516431885054413774574879155837170151765502469022312056339556818718981167475488027363435411735065964388545358709610028955751987435365791033125409980465234864668545026675817718602305014216080252773173315537245062899246698692953974999971288645055330214693962762609983146651613356714179006441158384549315841291371065016905837311850810522622106940920596723723687183539009385391362633943524910547897745712955900613862529989322528561229548727302573876410935734980326319838714153039581496863958735514220795298472790342968202827377371746153711479989191032213242070405555652056625377874536930970306484609848549229761573700742813719654582861880187859401990710189587251790304740089478219245749756666851035528215576634799800006366293910718966310733744273463827731938987259875846755433530731139839165683235012076140929228027436196667124742432678013240419461500767248126947979293334245436305306026256376567011218231052492343556773949887271868412541879430767512243294283644148730794339393469897135701484779914935395875271881685002040297183772246571309157051935201022732498330931248038697972225566827909526491644351204222732440985661669503597042115787868556809013484624145421103120088637586473965990304037406262077272562425096624116072664169348272340021228109641568101045566031807967377684363074130795117657336145038105755573055072470142543828296748609033316299142808954290803455072390175034167937456498701921851902672850728172126298021065610670524147995607895799366360155086170411229089820668231222152371420756308271764649313019720931003189345375072675930849610420996616474284535411970573636391612786361492918614419131656510784849307977693788243692699110744859931440672773842349610853807039166707420183574929532027641482976149068135748112673132838839396827204386526246022019769446586808233870001238992098084060812555452934245293797107700582727943192747327518430142999847914004239130509749136514241477476356474001405293022004365947107673815711019787122582313207036541653032071876726873826970065325329339991024106308704651640545093059254725943810088129060741061846260547213930641986961101111791318422430806855583953811402283054082577630783129719895782664590890871890614253582401771332330283281181442213292800275336841529915156341096903364901552867708227456419149347116165918201927631986657142807645811840179034549233094668736769952363641575604313435266016009331675958938036907235621507592573832355600840027585754712107223218870127554083433390907777858858747010267568003538577776782207959572754057606242321349414773875137040602558143119921012439014898326342726796985874652447798412856264905539405589089778638125087394099373747492043754466458754465921440577009635265487414330005827760131951239810080365993502850086566501679880475490271643068034344974854578331977133489674)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28559851261625537006045940597925965,233962301564951795799764034488533231853,5497681926989374117619682402260719753084131831166494836860481849387793174308176562080229015302747876737835169018760243551,671103750853195082717246386994716766733902811421529499648277080816336005364710288416592056482889879580475427416811872,81921844586571665370757615599941011556055268175308299374938752049718283720779438745446213168302619100793186396513,671129303069894342710307968110187521520950119476314332611766836119654341994188950028899372141105292736529254234302818,233962301564951795799655928293380368739,4536115777825301100790985238884,38332820851608633118822324277594412432760570020298832573004911001494314893971436492086865109788601955077498972552,74556815046992924835375968097351802846140221744867291769293166350176293509875212478541891386232916802716618041761,233962301555048275485372888293210630568,523346227616715785671199962174746498884322700400369896526661833978457510266623770113829360986665418517795393620781482,314022017110887541573751228515937937383695702669915519371130422283460365223097469338642942748519951989928323463621035,2572472061266967941196943200108981671110038238054711594500556643731385774992703600441395974543240246575334735473247627692,2572472061266967941196943200108981671110038238054711594500556643731385774992703589549701777081639584001539683536104171949,314022468416377922509392480482053426649174589606288036438056230924241427611414013725431825991449439462511988416031150,314022468416377922509392480482053426649171875508313678984612845206464447027539585989212605300119413663335472466864559,314022468416377922509392480482053426649171875508313678984612845206464447027539585989050346023290200299943894456576432,4714346501600092891179363772849,314022468416377922509392480482053426649171875508313678984612845206464447027539585989212753862596272569855416658405810,314022468416377922509392480482053426649171875508313678983608459862003949035902230684366340524622188926786071219513779,314022468416377922509392480482053426649171875508313678984612845206464446849117288853351162167384402781889687114066356,2572472061266967941196943200108981671110038238054711594500556643731385774992703589549037163083747126065087780005963999669,38332820851608633118822324277594412432760238709510947141553767068613711752720174440301377572899944675127542786486,38332820851608633118822324277594412432760238709510947141553767068613711752722832896292947404645662212857509554615,38332820851608633118822324277594412432760570020298832573004911001494314893971436492096768630102884997276691966392,4679299420362381972512490756542286673920927576844598039740450081617884735439230980545628847571356393230412217,21073691125899001374285358695292777849733372537741315328115098729379761794188429883107332416073639057785298660091685140277690,5215248346573618490626064907814689627756562823800151111078569757708277374161910113984236784026267308309987876518930524603,5255596000918726437339438644877236688292964476813107728466548810154224993255923257650324992671269461926173863581004704188,5366552050367773290801216421799241104768069022598738426283491204380580945764459402732067566445025384370685328001708698045,5336291309608942330766186119002330809365767782839020963242506915046120231443949544982501409961273769158545837705153063358,661253249304096462914176464004812613578927134871207787843648852457067132189624944220978335994899923045376328216979903,651402747754997843111106703979776710127657200053591426176661779106005701746750641568124769431178694135174671219403200,646477496980448533209571823967258758402022232644783245343168242430474986525313490241697986149318079680073842720614849,656327998529547153012641583992294661853292167462399607010155315781536416968187792894551552713039308590275499718191554,636626995431349913406502063942222854950752297827166883676181169079413556082439187588844419585596850769872185723038147,641552246205899223308036943954740806676387265235975064509674705754944271303876338915271202867457465224973014221826500,2572472061266967941196943200108981671110016004164105658238657619733036664583330968764764018057180594507042775813517846981,12357672544497063102299467463329950704481236989681262887119244156208151335335763699653034504015598831821944353123430749709691932970691014,2572472061266967941196943200108981671110038238054711594500556643731385774992703584105184068655422226887797289225770084807,363527818257258120581845090262219694327011527556968783463549207374214379447791853594261139904215631061372450771608770463263730120,38332820851608633118822324277594412432760238709510947141676372705867197461856538435674136353586721493226249890249,172635677703364619258145658431838436145014793061272400300037229465848366740918096847181377896372788445973401994064845199340841418,2572472061266967941196943200108981671110016004164105658241948427931356751876659757384394009557040183422916039017471519179,314022468416377922509392480482053426649171875508313678984612845206464446982938095591989099740218763754647171444615628,314022468416377922509392480482053426649174589606288036438056230924241427611414012395960362057080684563702574865295821,2572472061266967941196943200108981671110016004164105752614925799417129759298548595157888776962964752490436695368870767054,656327998529547153012641583992294661853292167462399607010155315781536416968187792894551552713039308716385086719764943,4679299420362381972512490756542286673920927576844598039740450081617884735439393289342478222003066362013002192,38332820851608633118822324277594412432760238709510947141553767068613711752720174440301377572899854598736948865489,4679299420362381972512490756542286673920927576844598039740450081617884735439474418978474238941562972185668050,571203542524704830628966156804478353750113229595287846648004160353745695244046746927370771107244801108435,777481973775775854749009687474068107654700950644590069880064199622404034944875001623351162217028919855296566402316768276735465484021989338360276,5255596000918726437339438644877236688292964476813107728463255189544530410016552552962074960504224859267162492859882514901,5407230928428751670797814954485270241148292117226979311189327822688811324737808607391703160543087893899926560797683198422,38332820851608633118822324277594412432760238709510947141553767068613711752719509826303485114963492771597402614231,1496748683380823423312947943000415328050303825649215960,254543487018622575564236524918704929616741418026177153489180732853753003325104768521630128034341033945433035606181534074755197401,172635677703364619258145658431838436145014793061272400300037229465848366740918096847181377896372788455879339717121134903148259802,1414231471745962960962729233873620468899961184757943503264237915938940877786101008454244556719493637766616681845777499602470152808923,829309366145187356131633049269034648953735523692289274439932707898822862234905123141715947498781482994046977072713022247641740869122639964252636,101234053484519941677755525894001433586151064157613737634193089500737725706714281464177096815369360705050525317980212971594075052105317591517,101234053484519940934037237459598956171110293419468905571280848127657175604267551882689802303872712340222191956857884618223414942789556873694,646477496980448533209571823967258758402022232644783245343570295736539599358646770003323151425170350053479981670050271,4679299420362381972512490756542286673920927576844598039740450081617884735439230980545628847571356393230412256,172635677703364619258145658431838436145014793061272400300368553745228073830536374649822796479892876740212280684251864435169274337,314022468416377922509392480482053426649171875508313678984411977950932073243113176275367547613668009671067305672550882,38332820851608633118822324277594412432760238709510947141651852777213343245567322753974746822062815386179603638755,21073691125899001374285358695292777849733372537741315328115093792262924033770010056355962998761224982059330153750248537827812,57121234912479986484244680604673218792450520517027183853641056877745342805275161625027617399079155753676424980965,314022468416377922509392480482053426649174589606288036438056476129521949877582745982230645111007905136487456921725414,171941696872324533381312510031577217840355594188170350013623895999441808280416134435139620196533754648744527764263669519658298261602272651751,360143211697052047755211283885091906603090095762331695464641703475592478418573825059257231764174927254786880122965024750589553128,314022468416377922509392480482053426649171875508313678984612845206464081652146588811180642017775105974535240793827817,314022468416377922509392480482053426649171875508313678984612845206464081652130253263320795102082021229188980473440746,314022468416377922509392480482053426649171875508313678984010243439867325674211350203205386236916211965892529232128491,1073202298224606849478358084978860516557251721834503314236617111682599051153792879477062228472500853637916153760750414085002982825325741064956396,79967857157703836125153547850239889394761160352807319555881592429373482725858207829048928503214708360848942934509,646477496980448533209571823967258758402022232644783245343168242430474986525313490241697986149318079806183429722188270,38332820851608633118822324277594412432760238709510947141553767070075347238087717321088623175019690541685405755887,360143211697052047755211299564399194465434268524358602765671987161108909561048499564780742963209145196451665522706410253431450096,636626995431349913406502063942222854950752297827166883676181242648187388409841121061955242056053255707868029870254577,38332820851608633118822324277594412432760238709510947141676372705867197461856538435674136353586721493225444583922,314022468416377922509392480482053426649174589606288036438056230924241427611414009737504400203856429236749249066150387,16815741970008914239983919107045335599935498742,109644454163579957120501002177921126898127723554209367217743515572537399733147606535790878710441290234,1576266433795916659264022086117056746548246023939907761036893560612426014134885068149142982297379522986315568455376402554940052975620025273657855]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8033268710071550821727033997919762446425718387197746729416304892350955874272246444329588733545967761018894999258176943185208670463434653498969071714439614412311788407063627617007354605708276210707472795762119027863678789944934647441192087462407268603990541176292212838443677137026915133240763379843284296004775832493878809757281652483677110084592901644174017325236839887206721057704215862956702957277004809471465617873424306982694868442827481459669784363835818627681471791843239869462603163390368928284904624611797303609815344703833879175095523929899730569863288586765496470760249632369688653367174054960720925249006469694396793878451809973749251257073284292801031621398158390081202243711594374591836034460086347715295316219624101635062937199511642802802000885086465880959115455994891999300606970918459730681836389496725532600781978229300729574499829137007401473701823525083114518672184215586005649670689056789195477664059902384561734148591420291229431193991065905932329555608753405877154900502977831472181177412223630410893141265626693228714198019566311409666445312713218475432858703004187170299583948952590835063719470788436889609675753693068760207756113165199465355415064644270715777065981368010515826689768044655523431865248124824015712395391591200980326419469136839924132953397171311188705518132380432377835877686252746766735788762409712288130259699709453107891286269315204096445942809586246160477074544209506143176966425310870226716690241945583756587480571360486999750123685229327197586848923182994727528961114980477730285085367501754433582641891889728130141468452136603255525775474154681430883555560232963459444974823329935100634018998760030984970622326438041574771660328420152893560585590551664472420599455751206774595612248799305423794013383913627988399896637550938761067740665980924575652268027231926582209640926123471807749117449644558360221320253949518559763107909487495218280250061055603010934217237341160355776947467376565064951691841198934143391923699583305841916562427189443397730000683892139835292595563461615902429776003819847370708701187535765009361224144203685746354883258556443692817046094091450541141352181303200459909346162815677136790726421344885601699058045298589994542177376629057655547197604255762316082894934581661643350831493572451783626665080013853774950022031616433096442858684916420115566829114342894716910781199875938126475155396201326213970528179108502558535557757523641041471138830836986486258525188155048564416574409161849093318101764933531460973035315314502849712186562946600613316505560125217154256282026451217083813005990341299923861539534881584483893872114176891743375691283306756094640787711979513036630482383291748427441096843574624598075461310601916670069810045840124581616337763335007131504264784681228823953732759789923017025264548225478831645591023962187883764914245343904819848540046715634425442284099446256099630270769548830773561336891972652041647581147378445046398060632681141238891757650295873582316483725225500960706323231878346613328091732912067405640966015803161929479665134780995911125233700380538731578381404968879186663588295493822166430499413625015533506942571384200974686369488997950179383085660254025708582123081388)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5376818736208603319483312454127975018730427613980237654365171083247378233198904121277676757819227693599799541257337940492,2572472061266967941196943200108981671110016004164105658241948427931356752607410576049845468658882599781057529054765361687,314022468416409279757704203996031237177288060435195856317485765865667331051468527983850149292489784722255156932094489,4045285808498052848899513117884320862217507275974466662430860865805059316288788372324409658319759737490526096234398198302,1633829685502945737846210752702475005269059428840291894390710483869014228536894415122496334533,898207368608236586191179780998933987348889344659059390251460556898459951647701873785967314249928444848986,898207368608236586191179491978259202200821606259941544530863403431842203960257685175656283923478701255515,493794722969419926261990625068102249702773183802513021933067226479865756406026549869666275484924414821719923864218468,266529523890696337730638634383004052386,898207368608236586191179551267428940513557624294225133014651376010810375016822819502120642550279239216065,7358114763638674114078142398285899384429198013159257061444080401352414918032409754263803997999370621016976328,60277676143728018342528152473465753316028134696920968295716334993720039338413668255988684700813628047855716510714,60277676143728018509414377287665189123042722982397376069464977727336207325809351364179010753169158427171371461630,307084202537008885883953883330021895167]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 17051184595799068825651753295099564747372575230929028932069609546087161114389915706619312352139049819764689939429206697535147605206033510824432652476581713043209587171908720392469599135693590986349031171808274775081339271266750570965625526453562123122094289035323512626189300168942387826497334657714027015250246518589187480667524027082847507872760763463655164277601896643952888168775555382782586774193087947976407515820513551613686940005463763350290137720040347407840108188383988229969235013647000020601864122239528628932348846236398083076953786397787294827072305078765428611937280233522795746787901171008924237806089060377281787319030281542425458009516507586150552856783015102912390610073047747516154565999483296561471996429084298496621504610023778643068443058037320106478065737706634579385613429121875513967079450096449426412116648342848342524154486436253315083948337485800816398814852411106704338584076832199722756041935198380191911855866006897599371261666480580069557864592458886947330232637426558674619519316206791048279389018535856100320610715832499146751682499833731784446518025765719271783675334271709390426849221902267484011848207907690729507051597726817013161051422151074318977418735615164603618282418949179910727724415340283552027001516829501326112118083361832676619281462650955025767756994916079300708931614232631597364489343110435309211980258394460402323173947135826336202083452708113500289715046631887266262012327454277280079093200803108559376841875136877053872203760904826583040549180704083378735664984995035371249992606443962142888221700712809766132921267453252289690803893361207554034475510621888331329537726899569793740983574046838349240336098644769378244890338538467423542434648858023758757833131137331354150258494794352507208378253244418180754503474319642918662816545102564979743572422195321432870040130399122975066045838896829717703228688538930799666851394084558074659879657087787429327431611801162735534444432102790934745737847983449613143588749944104831475927047554841045402139771025822722376153659758648228886112832709918602679549113096623499970483348818377648075201885397959734403019516980257825884555600091359119107323733133101060618547372146483497010126338906930270851908180682134840772033096007685755141971641441745493605617372012825471277494056753824491990037270217785362714435107102949772855254711076334372790993760201331717181662406102996383404952415541912928083347469516254375200189174193320373908702270247371653870992546307007795912142104222108855023587212875376196556067088711432202412806665856406571211164096617790251849013878321073341661767488812501661864298560211523057685085416215652573928915644822407200775914538594036696086847876745184556002095186522937012958627980989548428795159628127518876157631649100969584338275305602828071649594746977932410630538751009323289735682593937875832424519256337187346514607374925079653675804160313820)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [109644454175810130150290465329377344018654981232903020572615161551737820091636921109860577389330934992,53062953329446802666451658133421244409145341072513607117058858078937685609877117261087450345528109143781976157395,349989392016433829275309864753708543431325799649860304092599640491853474163231288889881743481360386261005064495827745987826396372,5457334272193309299035876944594731859192729879998907004615281411243519390827482202829609689451303989956080184160973597971,211377857954951661840702022033206528568486385353624656544357760007556794520242526974225744,28559851261621995014984613944143186,314022468416377922509392480482053426649171875508313678984612845206464081652130253262103771291653859017806163099102566,38332820851612460907922876464298499368554508816468708864971973071124488266953523582589213350165094380203925417338,74648442579281939360330429695495402173004270338611621589802831849178572104446906338284366556962074012,314022468416377922509392480482053426649171875508313678983608459826083526678316340774876928608967419312761939932851614,314022468416409279757704265101639121560315683867940671274258097550714143043964871909029864902621813426922952585227681,4287252296636135716218470056760725882596151523352879827455949114995227355338419837050991871795515321369509246966400396708,571203542524704830628966156804478353925362756360894510414796114485275638942893487115523774226614917901733,2308629782568754283409138409910422914477478,38332820851608633118956770642175411101213079731830299950635590673233990794708706411288461971477973003358099844571,38332820851612460907922882928893459011519938669341839335542285105104444567002007074264902891659317014672999296482,2572472061266967941196943200108981671899269707602547594271109369007573972612385212312806207543062990422512955730071498211,2572472061266967941206512655726830656209276050586954881974016136976087495490037229440073286082908357339646045836839857636,2572472061266967941206512655726830655905719204838379669337975452735700030090838861139749976691629645606303112712897539557,2572472061266967941196943200108981671899269707602547594271109369007573972612385212312806207543056944465177251683072323046,314022468416377922509392480482053426745516321728826610628797530396432369703660304237159663064204020398943935028899303,2572472061266967941196943200108981671899269707602547594271109369007573972612385212312806207543062990422512960129191751144,2572472061266967941196943200108981671899269707602547594271109369007573973708645353675855226933250530160862431794065157609,2572472061266967941196943200108981671899269707602547594271109369007573973708645353675855226933250529422830526064958221802,2572472061266967941197763552687005535695765506893339743231299056334380043622352521311988710257655407112303471228610522603,38332820851608633118964918786080741634864442258947563686860156504115014212881826216414139676916948015618206051820,1674865130926675539804620331237806129956643922224833413345507493429880451169621287804625441183315193025368673128522884625146442788333,38332820851612460907922866516983757180789130781143893872218361510610137688691714147934339587261396758394992438766,38332820851608633118964918786080741634864442164587750351832917222780461408313118858684134198024944331755570179567,2572472061266967941206512655726830655905719207552256693427833685971540403108067918002666577935980295766442950561049456112,2572472061266967941206513690353701314144756420105722513329550408882771479886166530415180638975985370413520690381301329393,1674865130926675539804620331237806129956643922224833413345507493429898552121903182896670266407441216827458335308650679763857687293426,1414231471745962960962729233873620469333857996855862333910770137283437407999003107786641881618217288981485816905724839603705284242931,38332820851608633118960845709017445794560156023284152457673636815230270604429110255694880711096965164143648812532,204451309927572697730056192778052506098223135037211110027527770194079413100818259265565785291106859333911194771726556502782225909,4679299420362381972529400110964043675541602341918835999525714655559971229978187701896223030266207136452292086,314022468416377922509392480482053426745516321728826610628797530396432004328250971511592420947098032663704230372158967,314022468416377922509392480482053426745516321728826610628797530396432369703660304237321971868306211734459144086859256,314022468416377922510560753216009665539128462294581908418485359841346073881945776189744934338904029072617021626232313,314022468416377922509392480482053426745516321728826610628797530396432004328250971511592420947098770695625355326238202,204451309927572697730056192778052506098223135037211110027527770194077203511913667953609812861521174252067171408794794053303643643,38332820851608633118960844714128072662691905367570744930538053567327682340380553935515430914317421342205839257084,314022468416377922509392480482053426745516321728826610628797530396432004328250971511592420947098770695609960552836605,2572472061266967941196943200108981671717144498956385493872409815242869075114659571151668127425705577009490689987199479294,314022468416377922509392480482053426745516321728826610628797530396432004328250971511592420947098770695609959479094783]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2060074048513543056419161272631853825383094411385118339246699367816287228547840261381404442310073085321511357737031015131565704342712497017912091971228563290819404930401788848488590848712034527473230185771016468131434548496203896841856575201198848938164799408414837399676754159523338578372028514161949381561996380805815253216985945611026060532666778873564543300289967437481918566597938677985484470372592496623342441843304045741280260951797668993057800961012311426322013802153959190874864252745657848106559484905983798630619912659484934371441884535867681399216152855747965502837163124482841998062497340319272706694925782222929598623595934998735495208703258439336497361600452835567603261834404447032912526234837045394215476184920216106730978785520622933284505057285694028355931239129714967832963717199715711777335018225164772285224765531104644261002661041048736228084664269921328030693920479383096546187851705822214409347859404078449125555077857100748174650212603028151669357338801701748263040406492958895058856034062167543923989590598438935935065350990853987527104404008383920835835911960954463590757238374056592776451054536012979882712876940635282383882833082232921427802329788739449923716631589679160829996282868963196684435438181489282921714986232671571021168110500420766998827812887215784174558022124273005158557576598800246200354561401201363825534752319371318646968548412813704612241387962390679964831175605573504801793406543722265913706967719331959829548624107492927341810830297780270678655245094037847664530834323156370288000184338008583023383821856155134695972886455027040040221794476870800546734933214140236776845230840115203562863754609069066100220111780756231997214311990908109245085062682043808799601202590360170911296780391256345713496644167673799640923985140903530164328097708051970422113804973552403763115753134440768689219578977584742283309664829579845807007421164613353046723404702596259842118940116969701136209876676650284010345447304742717829955811032478805118968841057078264389264569543280053753898465644617548514006241127629470219273936142727356048286966678764880656541784163736790864364059586539016181175638433356309391361969257053012651660508810092207886103790545101989493832373160682367372414608228360934985572574140061887895586289694290353853768116818346749699809406543211521304611171495451610035881130891906212880367005447355356963440661353246146008092996269156785312898779122796386287211894912268958793819824132796402445345027258407996095544465834799758609885705959951655360671333151329017886571607103537927856716326699922290150673873862512079207759851133092130930329665315219166003949612405398605646689027368296628720798742326635013586617211744907849602028515288447066484031872448421272965250174342477744201715374854119452081805292372375503461884326845336755909197940286417162310043210944166651901497463092505414723178670750793078619560442595007240231889273072496184591277582178017839348480629703901477770895166256)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [94907467501919670896285105224848989264142046906312492969140498333494110904880297259638872541428154717948493589388041038372329311689179770368,11585384216543672294495112286370113925553702855075287151638402045175886890033070078426328767791510796493509005159967858312290897926139393,11585384216542928576206677883892698884782964710243224239397028964625784443303488591131817271143145968160147882831614487652181582165421570,35038538817944442804139386087324263222429229192248434527365843225650909493523642600824836637553543396050842427934923024346627,20988882395507395038532438735743320053301656907548664364921020571938604466882660208582815224491739080551908375117137411250177357587262980,314022468416377922510560626919779132800991113871872510001005292447704521724480600304156654337772164942144772442795525,131005367631667999170937540630691621898235443553233676531036649935954919739572339646446329862724307371015020651880127340898762853101047229958,314022468416377922509392480482053426745516321728826610628797530396432004328250971511673550585512639471514004693822983,2572472061266967941202411460477169933358293473960067580803721414758509573184480527047863181258932126717948194827083558408,2572472061266967941206512655726830656209276050586954868494042803400767598156529685930257949264336146069359805285034733065,172635677703379395462325317045230182220165958457257775874929247544600166151743385722460616350732853308287564273547722607623777802,1252389994361172439335977674201381329808907,94907467501919670896285105224848989264142046906312492969140461278215530465917611696202760486371042410437225896420169433761063719450060107284,238297375529633425996394254308491548541918544598370204322989985549424703697519569535042562297448326194468050521725656559572332060,61791616856368848543432059760104675323194059039618427813689645142222544062968245113675268334534591750352832175662505470240519298316081208207137021472288,314022468416409279757704134731336636153206162687362693180721488977147614393870791934693831933373547428411549627297380,363275577443863213871316223247476534178011606638312847417289883587458861292677288972157947442332748511776204040285865,571203542524704830630969563755025962520228796061150579984889907653016459425833831436017184202510462725831,9991779311361264329008046492291729983873756877,78314483179431057966603967761121057792665678161797546904830933095161275098621646523401084712943889554292512763599,2024940592959130010221687143626978337052803437827391733358481007310756525779211606477852749520,2572472061266967941196943200108981671899269707602547594271109369007573972612385212312141593545170532486061063194779168466,157801685475037259981593686259400603037347950664651087947532052700706970057229653312811966845960591684026843118017108435779973580465339739860,2572472061266967941196943200108981671899269707602547594271109369007561998893953912525398267982307592979618952606572981973,4679299420362782482329305634630375632638824761615088927214174644513508716622456534608516533669195111632842454,612000741558603367726783650656634060553723151143385176019177473505312726008341459730541089168231624281568098746740450,3343329603260973124371977780694011536250624346668122185931880453975781,2572472061266967941206512622352033219641499165606472336929723415488644815008311268323857014873704347860449222648974651110,314022468416377922509459246380176412654731542778221863776716299724041414086193583355734876397253272218278570565414633,21073691125901105723597719729989712751945981459780182176083976559281936373293002155128588983254801312346872350554957149220586,314022468416398081033993424969449766376578911868269372141118442956191445564118657409803924781381258348792420631687046,21073691125900354189971244133169008526597606981835675210383706396238932283962364861025003311095388672574412949879485225873288,314022468416409279757704309936325837428117527761514239316366563733863327846557504901248990215906583785319985219481482,74707121772290450161940523001931053869119750260628154440307471105772771087372637079793676930156272324431610752908,9119521700719049034995255334952075759001930355595226255252808804638561487783586431489911723546221212640325517,1497414270502943388791601805095697038291874001415447769724616440589669361311784869569596389932117231806546934709285901689976831192978,2047303554053674929165854596294736162238355,16588313339014437651704161627781840923798138464631299550814841841386513754859088391190566316126101,612000741558603367726616764421872485630270209438339533123971758555466897201721204778695205463648785632792156257234874,612000741558603363898827667955695191869670418495456605062737147571020298764406312372839489772149318262455608243498939,41070674533155461434707513623807619959063007994034372691181029484177105081097824824164117366052934558646494486120098399629252,833037001118752387988584660457681273989603786235155147173538528759094093164522934751766815444010362342984750439887495910159833825867207360416488947305263080,135895501635223088909511532638063215601096769823376240373881831801653437856402102042486315026237992950,373037817085103401094443425212281043688055162519124720991104817463994086226916750092872785918584028004043028175310770919945493734472659908920524724189014296431918264766349681885148262977441624560996858404155955012022271]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8830606737081673125578145878044692212112280762899987115256773889387380764678921585784635402779992990764871556358664230047581439866737176462045328757058266901217102557351233305669505828722545715129196256264096331909671304645400960565194601665277577266828870090523879769864474678372316760740202855327864484212403802097263782722436730801401903697802933660874468478432875918337599881023006263514803496521618525573129986794338269048168970584742367742471826865523982510063409346516680463759326960658133319453543375361570706852063110711508295171182147851824459532341866970910096938900794078830351487009405091283517420194778899398604193788172464780890033572634896391906997437312534725713404343179862617789772749533400471371475354849349679695314397160322230918347075802344998703798007972728693988612387915771282088544942885680855121768823588492586755755133140109158814617845769767919474493565911387997349252887869622057099101579497185982673331704536733543545918916606344848587812579384518549158398581295527648216611533908428023070613248311980597244174218419483299731873535080697001732451386272595342082311762849499786103936965406108032492011632936756079795234585101869901181245203658976338022776820935035703418550660369566934609148015724060244983279410112240441876416843135320342867437134889619043936840758605886791039137457677813102006963886685704265956636587165292852666757061492196320966352020024467224921791729182673267839458898906835330055447425860047476863532016619495579843900300394326400427448199235176673699034578592748875916104440908837387732610381461928496152689835193134488777200456840986451521016495848576254720315442861572190964115810332229903195441750886355625014376263045441074703397457113812519789199160662914247913230347364093300628212623551264011635485861302446326115656051108388738260730253424993732776841639211586155457775363944398288377894384329429670376581087511323261797661553997437640780318154681299792418347246778496310464307849632493934155670446816372677742212162155187331449844011446450327245444617714803487321438876276992993540073619106602438107220230138114265125595573537311585926588815270526163917708565073074449594717581329190679626342286046746208189201917571696653965872619514842056865266814030878519645329719188202623641639160877475704387634305398453735770234865609871861557777056675426796732329178497349421162948960838631874499137872997312500885846209632193974536064907096083355319924355958714903190111223202731538607040602554528580887939852400149971351132242216712456091467519178746378069966731510343628071834141144772355757056301630698398270739108117487834562802175089560295527719583619480190507021280836156242932210214506060536234670718313958447894044429092821942532686260559936409163264197053603385330298774676859531835154095834593261095944434022280282309947613612003261220853776247125549609191091784829437546682027157772128882017525060062817467992166730370351815246118670346098)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [314022468416409279757704309936323773312764098098831972339401149679842537973157770683969574146681274238937390785868010,21073691125899001374285358695292777856198817444680069892268927950910045992621222737312604689403465131880407182972532427960726,38332820851612460907922866516983720125509446103212225645655575248000442947718113240191077916517006516663575753119,249914984625692740376979496070327021984,2572472061266967941206239216011435343150952607351652899267652846129525177854708949702438875945497227968178704642451026337,233962301564954213651187057964654047650,1158556283561327161785160882098782657763157984051585583048557309419753496189722906117543282389742415776232936662670086861377962889389890391355815,238974296841674640561721015583917106086709296377909340967152838253380920411938952490095699894273826470895261543975093915277701551,135891462873206273242760492054788800402893014403621569809724408828657256082029432188542735513607582128,86383317097998951235527954462161175635308213525478500482691507,314022468416377922509392480482053426745516321728826610628797530396432369703660312213176724408289089247476240068227510,38332820851608633118822324277594412432760238709510947141553767068613711752720174440271660965409409971137252798903,2572472061267224819775112271727259857415280939914573006054944487777036986040785885309600031824892545136908874640900862392,4679299420362849252296032870836281920325705459421206213354735131459486554324068474840419516970849016962199993,20988882395507395068793179494574280088878905941882460335505935950799712613914132700225459218888712056972044842233448809166722973913166269,2356941875680396012499739769079724884264858127129039119501739732125138694331147428043941274330830089574950226622136563415505195610570,94907467501919670896527196078274742364033103956501186133185170400187499852872480819010649013866594959140272914014214368592620360864427520460,63885037550868626647825796410711591133891698928933581509054579192015544053776454064706051254023208560789031072226,195021416025571050765852537542694835623356252689216872632517173173981013794572970732447631442566405154931478210692902442476663040034962780651,35121170814043224044140275851412539905048115636594614440146249339817338365758680113041772799422288209998179151100796427416063]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19821469735812941226838332984813238501545231690248315279457281920755634444375104516292561810377431702102944491665088682449647634536645601050985197520976603790831763265989702092205656385265754517369364873182983628186937407809662245597044525769585630431853730618422315743654378842033077796622386756927541677232869064070164708859551924150222991792808225280459061901014553388314726025253964681853976049342969264526731394308797823252649594436509852601529964474999427442233873047683715422780054982299941082847093406150911372972931075285709748187790530191830500799145817097935245268844664100351079519425539933309091082722195909159519178774259786065514901997344232099040125896802864329843709178124170039670744177086856693891748321362365461484295657200047774966194284098320889118076378286614812360751287662572869044041560305399636075933069342967702619506771686148948096031840221029725015205180024660110364306311260501622001883302875209430982485317465406556751947048778909356326387394505566410301214497048329677481700015593336197826983584747231715227155629003022014710945317614745698192957682704364671616778339782680671236316605138650710883221394908147667250291024611584020461006340199357360729811443506205666256804438034676895338653488357141856840108788112685565521712084017643430245211196110004071631693557110700665979856546441934430598941913578988549931066855439097822789571434780703204176273610539342525641637418175400072504837363734012170031817193954591055745928893566697452398992233670040905665959388641093275685055466856914114948910111978199584995736014758931306908024667005750945717584941132406193253296324766869224113759287116306001041252552321429097472366184000475303547112982314126553050694405904077940936052329531175948850491486577697362269655206508376441436581653685060851781733199380625108987449812039698164637238397593385790097878054688966332548197408085150502496914855711307028529319216011075300337524461385421010611758520149884961613867802344284666119965352932815637325322578255490099479979298471180206198128015433742927697420580294405823446566481509868594433247759632527342043394773500352249324244229545529508382431661112438186154669457358110229903720314654804899258070216829559397318988421780839128141743588312185566078715688794279927721693571155668610576468467166543870985322204457711297582589526046457518234237873373966221329555518315190447479190830500251186366666691644176229128473412224985326349043680383689218174437815814470799582444909355955792864975279090166373029164079996156399532804507236145806157871281506925303589379667774100278097547841228721718604664799747864115155335521894470374409569990826690299477998070103848720676143664807412511957910718960362696569106317769508016095114928694010734412017073105729891007001980372083972803328575718845395710248894150888727892241571804920605)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [249914984625692740376691234898991297047,951961242420503894207265919606560336558397095504463932065257363436968362014591952696178872617935824860066,2582563900555324998938684746589692122971469473602436908462542414573172967594041204690079309044235884610589680281942340515,2582563900555324998938684746610063975675858009937912366953111590057967406220356378765662795555616581956166227546507162532,38332820851612461275078257750305354008488656183806172224202629136644311951453139345207217896519717722305106916261,314022468416409282765441087490503524175128202302726568642710775257732453826674649954106836246054080311372961401648038,38483200975586846455009844407953458823925706281091086566797343526356963562415239969441249737343387154152102671271,4337686864567520680967434438427800562384113619135923637812784813776046900765089448587931476461682130581103724016309482410,4679299420362849252296032870836281920325705459421206213354735131459486554324068474840419516970849016962200492,4679299420362849231924180105887560197068785053683913885324561033523298934858788734351192361630697329489195949,314022468416409282218628406294749693156951603055664463532725639204351662564630634021977042679755553358363449570210735,4679299420362849252296032871088249126554912321585793560921749857850216637082049230230381506819093670874166192,2582563900555324998938137633523089270521890724566079691078771094979100268561552790169056869639812861286956968884574466993,4277165383049858729540126188691989130163979140224383691470978306556661954122734141913579569667445669750841860861968102324,1414231471745962960962729233873620468899961184757943503262428333220321852113957169665866799968992540110653977622938002439797139944376,38332820851608633118822324277897969288461353117948449002227408594672079387970137231208837083461143371985828557753,4679299420362849231924178041623989273133598627281025816264766339726190504479648983904696320615848914901382074,76932222210588942429040962808541850211653058724534834149779466631538714776745368201138667982142105743376033451035989288666628785896002028298131036287933,2572472061266967941196943200108981671899358641355056918966247449535091791711411941327827383187167235248992094966996120510,38332820851612461074809101278012267952512112667511358944247455928866567851925337244378253132246381691964647125951,38332820851608633118960845709017445790036806452408844605118759046471178099429412318290459134341021998678693491649,38483200975586846454973174276020276709882304057340264616518220741706200450759796798727338474519077572717083472834,281811183563557262187635827373723890627,4679299420362849231924180227156148466904280412046946261719336597469836054570942309025632526272186359732089796,314022468416377922510527321381566063953480625116150841314019162736336365056079921125462940867699589034799836638065605,1414231471745962960962729233873620468899961184757943503260619192280908381422429367380461556145286517987029389558861822967721656169415,4679299420362849231924179255821702354039744952315992849959883276266416528501181683119427656820043757127840712,4337686864567520649610186460476718808298620936683294175287015684289587477430853438974961074322939093856382537746251625417,233962301564917944548577176365174404043,314022468416398081033993424980888443751367055497691242712175344253397070795970541800406684443533257928931377733022668,4679299420362381972512490756542286673920927576844598039740450081617884735439393289340059632259867183180526542,4679299420362849231924178041623993796483048182828876193263459096983184070464308530710173280866838820987974608,522114914923078462023905589617927044816660623275572668913744392324216957192158621537981416227461023519791283274101728,38332820851608633118960845709017445790036806384999104508114654458347284315981314627568754248283043245861277643746,233962301555048275485264786507111642083,11585384216543672294495112285746273339197679085102591222687676571908202115199906684402225987628177338945360167507624988758941245259232228,4679299420362849231924178041623989273133409897780926634281102213996895622668680404583710466944920538616804326,315254382392007446159140243677613087523200704564473109586082142737105233509817197656176641014153881539315402522342375,314022468416409279757704130657264683484233990481741661034578653351181774943752002564729345316578232263298748197745640,38332820851611093876219897029828204822446202080725428709144209508562951632676720502797553692927683306823971091434,314022468416377922509392480482053426745516321728826610628797530396430908068109608462573030759559032472247880265085932,777481973775803580768781526175441913150960439156290920638759020138878374439736183830736849696898610735016981046683624775704057569342444697400319]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1932189549369695730432472403624485498768721919212412645527957348739590721577340808178832724289919529732876126068446706821832035142671984500853730323255668677797193317257459372445042621531355831055411608680594725845693046320397424735916629691703373517190455497788428498161171167236578853207873793559321972170886410872910357832872866279878269757292791528086168105408464752243235134051321700565850221044940088949170656519179046552105564745228057186427082326592138334967519055679252846355186836284819915107379937767654385582679454433815392360719518733198257829967943928995965741534058688835937890437937138848829267148364284089493136177405578640011039577833262918262274407318316241334247081695321054162850120311990246081601718793098784416071702354803105167245797178898304787777597692879605129518293654615405730097502185770645274604514055552129430514576364114139043933845368666936639325238253749148146887771158829399930081560247941004360474383503056063628909274108184350397594592796944485964112632579083263109029832044971386943284465989997988948470519944858991289855287396807721281042725885761544784624020437215427185702826982330985847081571978645314927219423587163584121350570899632510055722832135730806660434602043826905357863479146605061513651455130076533547079650513617065175428057005404490479780391757447357234394257250364796178265738745202176472507289048557527217273580329304079904610706664889497962729750300884651257755879837443070598696165375782934336360361370593748024363178660029473242305494818602839242734602143616823415885142261824914266738353051152204473426745930313484430563772593397716945331764980435553540096064353591392248838738464441394996913296074642925464230197984456816317162631937104836785134510571269007395092674674499026679207825368804056954316370539086973400314697480924676102140145192844107342997217305418251280909069902954021672154451467499056707651822821424583408846176883770502658299625803875281431313340982171096733142156865141758658024729418407817970998803190971171564680851561745751779731058734547528083227477062928062038591741765199657881169228912283793004128779987871496575297727194188125328841978260284372091016599569948472787247734785814080067195676465419453055721201510738995207388343251869298698791921269260387202138733739434789553623925484037162923219729056447376158580661319823498773175807121977395728662227310213555575465178757044968364545271808964674101871049030538462077364854910294325301657323182068663211658015698158815802764999042121340675810746254841079857256242547813392036666633225937629391093087281763258677181399892462210891368069451861590902746391203607410874459429894759387860820010009679227292318883424969353877669702819795463848189789251583372664015725610643822995524062182973746020589205709289512733623299616355358143951556382398592723388439970073417139708468219231272224616229265763316568645676139447998439563526488071465305351992862833679796421431116380753477285393744006428527281)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38332820851608633118830474411642628497891040111660983167366693738189337516218008924240015516797721197607706014724,148890899172158333981001919717132219399,1219714247640943584678023723943731783545865,38332820851612460907922876464177082562789848582853743042525977709943945867813921945611212398300725160566948213791,777481973775725943982367582001962920051851648256511942403198658791146149588827771349715451446543591752325197297533966600313583994178461375771689,148890736912881508309737664857689306156,314022468416377922509392480482053426745516321728826610628797530396432369703660304237403101506721556448060663272682549,314022468416409279757704163253819255111113918155381515856515648341193576046916549772118517696518695482071413394879544,38332820851608633118822324277594412432760238709510947141553767068613711752720174440301377572899854583343517643833,34401264526974030852446775298765883,314022468416377922509392480482053426745516321728826610628797530396432369703660304237321971868306949766364873193796669,38332820851612460907922867511873130308134031906421913547525026681754156078270018541165084441095856136523262047294,21073691125900805110147133428339442030477289914649587000928423874945867128620100428728938725393827549913371554054958382953536,522114914923078458195816185143064411543642917359724932997315899369310885854058435570171578723562150595362233579058241,182789827942253831639599829723595829869613525563409151577711967845418623207004988961132371817885404273260123865879606879125091394,21073691125901105723597723557678481122217152668502113777767981728261387308317296250742608578255749277133653176263493413876804,11585384216542928576206677883892698884782964710243224239397028964625919246327833459009126035710925017570661081900723813429751024372003910,172635677703364619258145658431838436145014793061272400300589396145058819838129537312727880855589909681476315627800049125951648840,29089035098832205321825470496642034734120916081255734648930811042814295795525575133717810101763053260458747101063349000057929,218340383264688674830877373507262020296966235701950280018583889166587708257834575987848266,4679299420362381972512490756542286673920927576844598039740450081617884735439961196808961879031737706216535115,2384669926794786497281830899608559911223207895704083988174315479795104248211618161033933797448280421716912652458623104001150996821068,314022468416409279757704203990559831562788374836491561995717395710422798164282947532796522484528248835818019029627984,6991154985080262672220411055037565473901680200214516152998818786611694672011972106849159578484470485792961619,5538217972777835476626891255110820279246740009128624642996143897160886418875461201274158943289748908329875790198728668244,4679299420362381972512490756542286673920927576844598039740450081617884735439230950829021357036652402940425303,32291319492581300602383184215651416,4674761435005335321266381698137,38332820851611914095241685683942656656603232959623310034753385370085332309434356552037995533866527158943267009626,4595523601084369797484034438236,38332820851612461308432683331861808214467611779806121478918263061625464564883013099933535639503941850726125384797,314022468416409282765441087490501642192403157445317561931496971588087986535516740463596053663876553108427358821528671,1414231471745962960969493495281169863013302158751987800760761727836765917956740920604827629508922778128615559188879864547633516360800,38178554669698123814292884152466006366769852227276031417872986214388525783838033420911522975909068262630702538014191895295073,314022468416377922510560614695573131915961952606551764873275565402823567502848267533162258257853696826251738829927522,4496472678215778937246222431332,94907467501925763519166221615486829471533189941452570718760285081496347854610603078180154708028052565881063397793931093974694674134917559398,38332820851608633119013819088190107042845749360042671256831858704946623091767404404705974152154831682379714770024,4660468099328384254674424335046336571737164456812566510640600692460976946083239995511557977445512736890417756400431248489,314022468416398081033993420912784369919312322666664452871180872231665757273666213137411353457488572366408365872624746,1414231471745993226636856411795938755488401696244200329307712622385145836593316470797744211468139333431659529794104426448239024256107,20988882395507395038532438735743243900886330244497271146897370356980995835701320680085349443690151812444899572166826250587516046208513132,1252389993793096581571364082364810000643182,4679299420362849252296032870836281920325705436382937158278809391209796409775068781287192067507974711634146415,2582563900555324998938137633523089268579207007332879436842333805130236214287789027818205599814210071240789770809628537968,20988882395507395068793179494574208416500210014724221929069282141439167615210033648913952247447947949815079779509595348364185900796720241,314022468416395841289251218664142096463198719001038070313145704964510133293330241711854781043967594328874620064740466,38332820851608633118830474411642628497890487891070108509741907827251552717830360946213525460066170637690167473267,38332820851608633118903807706790669996997145868209915377246942424736496950869866851390992148328731720580631475316,4679299420362849231924178041623989273133409897780926634281104406338668938016428251565754894299936627621999733,38332820851608633118830474411642628497892033963134921008552084343033505407883161883932010471051407800275034027126,38332765760606389352264554262199455247033166829822025891843749214823308357486823849322627465324227510636275414135,19472351305841443389092801355330680,4679292695386522039930482976182132874653515095067956115055262169693690620713042726860065022065761005733000316,249914984625692740376925424283469722749,233962301564951795799764034490412315774,63019138334329901744687009957942897252562691767452229663091148114458532640174472275458984095694635866262270520813348613831764101024526570211356591633535,172635429746863461488964213786114681843338344676610728087369587071531419981918411553205104350056519825963981125512010574495593604,249914984595977341221968554563158586501,18418250380649432011517205115319479,571203542524704830629512562085856665717062237900088016730648352213871903784588525356162468862911884408004,38332820851608633118822324277594412432760238709510947141553767068613711752719509826293581594649119637614184477893,38483200975586845987713772536292778206416544810297855310999544073341789681645369159502251175398577952017162024185,6369132329170746933103555231760080239110671181235912465679676914329386642201269762290400425045026025155822081787809852678012445362632915901413963011,4679299420362849231924178588029270651445376823750962379375259117939065602998749689845386459028041705067754855,34401264517302033945717974477583721,38332820851608633118822324277594412444521035367288404617773136034720703653350948670828871111205547037130569659756,4679299420362381972516966908607337805553985123377421851073807175874363599366815814479959051368576853859218859,4679299420362381972516967394304216301811918583114273007932998247241319859318336357005433642112418630575699404,4679299420362381972516966908607337805553985123377421851073807175874363599366815814478749387444992301785527780,4679299420362381972516966908607337805553985123377421851073807175874363599366815814478749387553098486736074229,7780389545710693874397176826635719455828576007884373848612226737192080672278520307964919215413793789319427583]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 51884218129145455446678248884905145348802271249747594643241659344325704652281459329400998316764264638545772304150915080682337592768727623778989808009742410312921827931476482065492883134541712968048350609780740244169701875178378826885746602719152461463269138718668874942132959176698790026655972169665944892706502694479292136952953813250263002429734992001359558508197573123994449645366677385970065116573457472228505877192883652724185117702200771364709990380144913296178773895166110570962472240999078099622634936340286027202715770835992715687716894308716795438801204752380041891288814697918722787526029388862034086621699056925608681319219979345677660760153429547806525101025444699874080054319134743941639212061593581008957807628935390999772083002704030107070865950073849968776909427919229247694800323613210536890869534870178493229121525720939016711808325104443162747583417411207027472602242377076987691432951222361366613751924679529863761068550138456400226121434894819433107189766645027447210345032951514572506868288901479987375114288407468185335978429024325402910199357058744087360378345015454687388826422948925468941792514683015736547529758338367078970174221959969752402158990689464919797890601553536974215880589538305766828537190879586455126906385724988727184863508731432964593831822621119671672542571982412695365913564274062063824893790064939886511120926296427903968346833579612431791291419460175686751282880125180834363469658062193475736813643547638458419485871374122808111918629494413098152983996957967513477247211879467849703820049867145781250455877461141665993941869804839748715391657756952050886125433606469449939740085881037089979353468067324904623252045944568686053037134102505206863872843857929464539342223293014345340065187530321994085247614136287739513235052662983114361822298729035648051970131418212196673696838458895420941571953752579059416557569098424575102164211570715205637488620582557414459288910276247068924200799992279940809631042833681656304592861340021465000819754717944293982437432726094650274253438741182257988165198214888152631342480171411650751976622985547746501137013101986843148173066561061113346377231876105191181234317465371244952083777237583939171637449716181102173386770456662755984288452114087139719565813861470955195488491924434924802900834727023207913264877428347380591071836835236198958334614452915323162343724323513761061552782934208588584226684865262880493870725908744013907627356730067888610317403856463903006612879070750476407537113050010147354140157684608086975579485193556882404565434976846396134147222544926243419398968841481512909317853456274599261131178577752399616289950719595143791092461218710555159103223056405687638911953754887167559726000147894481794554369146701563217995509932837936089898149753418645373204117412250342605694385843916403615889912273808221267739187304260312622429125977565636865267757221868010703162944449318130596916580083513206989191127174218459420992501165173910602549155632748683039012408151752717609479071134002755437057287293523438394567846670181726640834872198494673646711225162878563670545841950770779355550410416713655693192158767169010032434277639043108)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [38332765760606389352264554261410216360458798009439830211136242945367440799223162941837550316543717156699590735455,69726994937097757645204170176496175014287011673710075781849133608853274574378929674144254805082748598,636933895810607692131510874424735633952522439169906144391313365725773128556455161711417157985200897021129303161549542418285879199359223161756609677378041535,93181345580028631191938884295209694615843129013954,17363644229622328481309528112445124,116206206350159165923407972010730208114714489525582657881892473370967679089235048879531116920400099015,38332820851608633118899734132404174797662110858964575016462270306081155431114511999999160298650376381097452877513,291097237868848164196230946157367942174079627260542003159852818275882880246370428374657039129791098934627290368597950982147651277,2572472061267169775808328743626413117879383145235418355737418074218068209274683754981431233415648803881922987779900421842,44194856536892808397940979399944707793774763767835791285268136350629410128662101416065374411837829920548769085140,36195386763327378109177082867136085990624155888062120623858406658479253363860338561212681135925144843461088646887679404914389,36195386763327378109177082867136085990624459459722020830604505369486655837804572211309757056515256978589097825658146415294166,314022468416377922509392480482053426649171875508313690504751684499161347570618157972171093578931216817458221408171735,13720711423495400801620538239590377102715682343895681641822702573014836607998251241633908808080130168482240914524429154796509924933351128,4418382173257736543036935002656447440461339423368920261550548837927412984658470825631045131645628440861732350319512368857,314022468416407041380093979865763264861116587022557272481709329920550245343034220946249091542720475754184548315936474,65839024979736455426170453468381232921427715507444767485964251906587608375087497699057645411893338200331002164955,571203542524704830628966156804478353938842729694469830312129622028782130966135604133451177330390098622402,15991866165975097645832010383060178950243345043795601028546630519192562619155306133596874925885869239305641406066420519516751119780001733,571203542524757795059416720874505841176689419925443743775220277924687528879306673737217118529204615493586,522114914923078458195816144393890146897581817662761317821374016514093145632731378459240884572003468035979673956628479]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2256362640535546007342051610140742081135984653629192228291211161183655438644280766549789802924931556019577808054480835334054468109901571824487957835164017783296188497702644695480087158082056575425243584082240116771844872414206349249900494662394854508942663903501343459712405036495096562859972768287568739344163650523422891600373797989509522149117384257476926618120815055205172092278484799040668792593041094061342627751781032485682915068681996404820727701611319119004797073279904345430457346604436696382370092619407354241146195097992501560630169216758964293927009784036141866678959047336977791304221121187711911888900956423809023207616863049793499674421826517427779576403175218131737621776480148247289883595681994127680173002933515219486327105518444439966178011454268749299599299084158184075710430869546206186835458405055989519469518527695748659804723266691225480183184306057592262027083831433693907069857343633538067108155551315243794876842302834704390696597539369599622394979711132740663354779472109338325807106353798918341923184384746453083563209406392072061329946676170355548101734163071501060145305693712340806769196350989731082881807115744393003448276740278495173255973329476581603763859044598776378610164075814798405942919057080685691034397211772473212458270118633305480167993317963567005264434612220099906519236309975491166288961968365245224758000865334575563531998821921793351309166767123962673538935884033312137297891711285010490755691277327604859401000132963278332098101143548035602339678288763740826692562479451648588915024275450132289298578098519896710547811519333928038954186140162515246797346235270128234740000839606017693778411791283581086947676563656393718521505443661603735720014169145923313706852691147468617353755703128052265343399685868086463389237345490747650272222790234914193667481139476781495756936664457971355676103227928758188282070287080240233638227455964141389625233257379294363319166723512514295578505760658538953430709853549526449068706058725649301505466005379925441578833921267375692081686049314195096496949773939674628104649727608006281807977286172875143172254859589161003598451291457696696397866021846730578811770334777065769790087046359302944632889001431907765688695003955471280022918639224535786283791448471653141399925711431753451230342475606808029101165209770510088725010892733912068726064687960776181882122341054616326062910597377802111071969967315634289934651072042877455064291650753767288371824102083705968027058456183603217964927783983311423699866567702724818185262613277081118388902148315769069185532296231196435472242301500381922163191271253925014232170413493393467082941890852243320659029118641994059104632285481769151481755981044260431804053511820178134203440671366072547269996755859974749190940040946636880070188802633309477113795021626255000002945705246133364259113991175454285919945159776934909741876294528417066609774645372041673345765743952)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69726994937097757645137470313046674064800137902156961708023635501560318721452099818708671158594680850,6477411295098486653619588327979208198015551230942702808725414116283331131892794801373001027125947306977900566,38332820851608633118989372667181147561617481266135054298323656723613171032848590280128261614993817532618070145050,69726994937097757645152295320517857358737251872426183599130868655723067601689252676508709723004057922,4679299420362815857126742930893262049771552586831017594466755620991672384267227839036836406700078565054069091,1674865130926675539804620331237806129956643922224833413345507493429880451169989098708151284368470447098832774354721161641951301319044,38332820851608633118899733634838001024823615084919238779013489191104474545282964394208863511159471839575363664290,4679299420362381972521940140971435671975538945858890059474811737382353412090134986462763954022522349752007165,70713562353794147518535689011651978936192989231614713227491839]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1184624290579827546854483075952696541130399599731251122309579043125906204934330782770593242512629626727385487700957283322213571346885884766417096628538843664728189661019039360370939198180202068467911492621797975790638191801119747849280965119207656453557437096665616670293465614563981343559618081598544509012191244128912976462359126477722967772216619437817126404958962350761914505901034453739150749610687031758511170237022947996576950798490710528154474697111270745119324750426924183712707723167783016662345951811519070682862761705727689736159981188700435629758575532553784911738390609746135503698264371208739202103849270264146768932811993912650459952679704656081633309954323696546248648571061468577802928651939125375114151807042481068228882558414141479035560084866359205646333595319528072061761813358805185270848924629083898526889484156190414445094608021803457464881759665844582074199299496937506571158543346871485448928112153540610273454066566991309119655673780354386477574586908286426324694793280606353844042880021526861202542888179805780416188499604834358011398429365109274842636508205084366549289525891703546651564986692266509744090881526589848366277808707026601577873836382625341025507376594516991257471501414004031951308083790443556369773017841095933106736806844975758830048611105568795069725417898918451124088470039123956093136454451436806012008857828734706204321035541748912205560683619844437857899722666570589794772716911088530431489977206918397890588607264645181984054974784894590765287073832124734664089554880872030061677701288121979063240634184151928504872374568087390597378264351128264496453628022445936917024032420306948431663223784477242013294749792114496860815787398670155238967782263615072927302706575324491317020427666943931734207162469635984305152793637759657153010853056338993199422317111700968256123902712083590208962451841954755581201135093271497637119524807807734983212655489023462151293755187394615940456222072894216809163879445046186571848051691918675778793635136724987908640191395581060919395296034046868560396187245118155367558016142590939963971786604334185685932074186796152154810494690033561331936039402211714715138107703694496720344111069004779542989937749972330627057864140444354715828374771787205169000909051448730997552286793102150261466110585251606214516067409784285459260664358836370805531416502093635702413002447554909601301180043443189465100315043784410018947601933116409384474502644225949857027608774295876010380068684317161694350817274804956141785538988710378421523379935592176820064234915175343836029898002624554582168730148966867035266754093983216495507596748293253519412849821112287349784259824744102749927646609684537834427892316646955564175446815403339138205358763529571593828902985252605279388913620715232888096851811033)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [314022468416377922509425871582740148434693215386145207117491261031648273316771316750416080031787686763699094536960971,3560994518424192675377741721641360832485880571608807629696268869615909033319976699849034829001471844315177057321778002916,69726994937097757645137470313046674041761868847081035967773945355681847445118634245975184682638228464,38332820851608633118822324277594412432760459592357283923984312045400518461556221338441318899976326692332288195579,427425235276322888712063585964675705526702778048693019091862457575210313812701810754187465009922532338260867583932914508801865368872368370943556221556341759]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 529556832925726714517191838037063209910022987473918935482445724706148381758636992553481963123589983728884521330340245979830931407112086217936108520927918669502877554158636679500213557637326473890740926708615218766597686271951352108205198682399985477726152831862189960902731590228108977962591666187711097762975386883115023822420459943868608244231387230656155971360187206714472949843225305831465766417400521670207955193140689028521885331846951244572554184333593460099280656199937044685841540267141666097297079233507969365283305302735580809654714835689183633578468455484873603568773043225512675172619555651233406190187937267070157427027922799994592905299811012044830956058658799165113478816878384507322968746838178537641588289200348900899247613961719033200834738839547628170506976425266365951352791325391421950161982676938013772970840062527569940510252488324123544760557686650106915011324586488158981853551478187771901182173594861440978719986796859482431459354148153402562671957958010500683318749541817472846586333563971982978994987628359223885820848485803519716254480344103305617498361866244913950153980083143631147639655287517529075952205469366999742189747701350694561621787801535520135022035966555904880444879605884111738303518769317400884044995168780744775454367628820745535950390810665759479765420622466438002833859425353167921277954371861795609492350731778570901595954898350170018704002189906757346256846683391167656051938108166716273999522635973501516000784601398243422790185293340650711071888855683336533694256333514603816570086484859298538265631785375269527611224917781255795341262466960961177853702417657811769814487102239505002529646868748184707219396047245967644955880061563975754340282185154123245487677058735507759266717560416282172493739117052989774851694107993315602147940363396391575706328935003545139964956150585412816508279747512901515508515580932151347753882604087432566543176956428326011252249634705675789380094121573714053498426623333662667396076155427586244777748708087376558405401623593155740898213332637996215049251169845462431532534012397647567872074962074551989322109521108305299548454318533711566045505763327215196733457085401585234923889168216249108011311607095274945925158110489934297460417676590010440704292676194731971479052603261541149963383914634766116785722750371835039138187995017180682028397458042783676010676204456066511495240129202853263664961506060849652928673305506122713886511956796078145927128075447997971999611758506041240974371312355973541794355937226239837115430406421007237377109885756092071356581681836718936328444528940579553737875614461761358814822450563595339923595732444090666020389085691733964969853945488634385933293715275913483995583824472140098551518605040519433074737216566291668774643802815074033)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8511596061657441118791195106573080327363509380747196773409905438926006768202958281979391050366024]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 73 s22 15360 (Replay.Compact.unpack 73 15360 626612926408462273453009837280615845033255448825498013913701284728048626314884646877827728839321076857566533494406973770636863241774292298011572562218995589723987301369795568512169479510890607459450770214038274217064596318294637052679939575782664435703488398395926541046731740521443568914615102224886128134454879981811495967467278238170088638103539171766006737294254859431452032241258663822545185)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180819026115208943521438350737722753342309913992626184 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15432
  rw [show get s23 15432 = 61966860498547015211501180819026115208943521438350737722753342309913992626184 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180819026115208943521438350737722753342309913992626184)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180819026115208943521438350737722753342309913992626184 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180819026115208943521438350737722753342309913992626184 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b26,b36,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = true := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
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
    exact eq.mpr (j12.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b26 b36 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b124 b125 b127
