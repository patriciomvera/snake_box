import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43433863553039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831885)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142857783157604356) (leaf 683387635040142859982382211090)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 4374805) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)) (.fork (leaf 65426780774423) (.fork (leaf 4210967) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84114854322197)) (.fork (leaf 84114854322185) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (leaf 85216110829595) (leaf 85216110796811)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 33537319477275)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 53328528793625)))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53330676293661)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101822022495500225963294736)))) (.fork (.fork (leaf 70925010083873) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 57727649128487)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 96211495673895)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 32439284441139)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 99513654485013) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638441930775) (.fork (leaf 65425170178103) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 35738356260897))))) (.fork (.fork (.fork (leaf 35738356162593) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 47834057990151) (.fork (leaf 44535523123271) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 57730333745221)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036))))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4391245)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 52232104501263)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4391247)))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 53331750363153)))) (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4342099)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 52233044189211)))) (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 51133398294605) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 70926889394269)))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 69825498701903)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 53332690051105) (leaf 70925010329689)) (.fork (leaf 53332690018337) (.fork (leaf 70925010329633) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 53332555735073) (leaf 70925010280481)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4227429) (leaf 4358501)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 59930565173323)))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 58830516477995) (leaf 68726792478765)) (.fork (leaf 59930564993069) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 69826438324271)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 906244044492249402425136169038)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4358511)) (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555347) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829)))) (.fork (.fork (leaf 4391285) (leaf 69826975260727)) (.fork (leaf 69826975162423) (.fork (leaf 926053502972490749277473914966) (leaf 4211063)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 4391293)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841377)) (.fork (leaf 70926889394241) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 88520954880137) (.fork (leaf 4456841) (leaf 85221614641283)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 4571535) (leaf 114908697059465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136283269) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 87421443301511) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983))))) (.fork (.fork (.fork (leaf 4407703) (leaf 101715631349911)) (.fork (leaf 88520954929177) (.fork (leaf 84122774085657) (leaf 101715631349909)))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 136903761797273) (leaf 4424089)))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 127005338427527) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 1044890913106887354728030945318) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4571559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4506029) (.fork (leaf 105015105904807) (leaf 131404458745999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4571573) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 106115691405487)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866543)))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 120410416455883)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4587981) (leaf 131405532717255)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 4587989) (.fork (leaf 135804116164759) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4522455) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 121510733455565) (leaf 1178595087991454503741959667804)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 122610245099727)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 141303956250857) (leaf 131407411962059)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962027) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 140203907735787) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 132507192107241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 133605898215603) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 140204444672243) (leaf 136905775538391)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 141304358969591) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204310388927)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358969585) (leaf 141304358969537)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141303956250817)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1335331)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 16 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 99515533533201)))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 137998977949721) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 138003004481621) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1335307)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 1204259)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13691412556)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 98967723868206)))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12885450816))))) (.fork (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14362001475)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 117661971955796) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187))))) (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2727947)))) (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3580043)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3793035)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20335165456))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22348431376) (.fork (leaf 23690608656) (leaf 25569656848)))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2793619))))) (.fork (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3350675) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 62 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))) (.fork (.fork (leaf 2482211) (leaf 2482339)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 1 47 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123)))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))) (.fork (.fork (leaf 23690903604) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28925394996))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 17516986432)))) (.fork (.fork (leaf 17651204160) (leaf 18322292800)) (.fork (leaf 19932905536) (.fork (leaf 20201340992) (leaf 20335558720)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 2 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (.fork (leaf 23691001920) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 26106921024) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 31609847872)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 42 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2891843)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3580099) (leaf 3678275)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 62 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 22080487500) (.fork (leaf 22483140684) (leaf 23020011596)))) (.fork (.fork (leaf 23691100236) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 35 0 (by decide)),⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34294300748) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22348939342))))) (.fork (.fork (.fork (leaf 23691116622) (leaf 26912342094)) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 30938873934)))) (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348988500) (leaf 23691165780)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 30133616724)))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 23691182166) (.fork (leaf 26912407638) (leaf 27449278550)))) (.fork (.fork (leaf 28925673558) (leaf 29328326742)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33354858582)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩,⟨(endpointC h 42 0 47 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 22 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831885)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142857783157604356) (leaf 683387635040142859982382211090)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 4374805) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)) (.fork (leaf 65426780774423) (.fork (leaf 4210967) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84114854322197)) (.fork (leaf 84114854322185) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (leaf 85216110829595) (leaf 85216110796811)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 33537319477275)))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 53328528793625)))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101822022495500225963294736)))) (.fork (.fork (leaf 70925010083873) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 57727649128487)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 96211495673895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 32439284441139)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 99513654485013) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638441930775) (.fork (leaf 65425170178103) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 35738356260897))))) (.fork (.fork (.fork (leaf 35738356162593) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 47834057990151) (.fork (leaf 44535523123271) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 57730333745221)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036))))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4391245)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 52232104501263)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4391247)))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (.fork (leaf 53331750395921) (leaf 53331750363153)))) (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4342099)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 52233044189211)))) (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 51133398294605) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 70926889394269)))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 53332690051105) (leaf 70925010329689)) (.fork (leaf 53332690018337) (.fork (leaf 70925010329633) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 53332555735073) (leaf 70925010280481)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4227429) (leaf 4358501)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 59930565173323)))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 58830516477995) (leaf 68726792478765)) (.fork (leaf 59930564993069) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 69826438324271)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 906244044492249402425136169038))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4358511)) (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555347) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829)))) (.fork (.fork (leaf 4391285) (leaf 69826975260727)) (.fork (leaf 69826975162423) (.fork (leaf 926053502972490749277473914966) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 4391293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841377)) (.fork (leaf 70926889394241) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 88520954880137) (.fork (leaf 4456841) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 4571535) (leaf 114908697059465)))))) (.fork (.fork (.fork (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136283269) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 87421443301511) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983))))) (.fork (.fork (.fork (leaf 4407703) (leaf 101715631349911)) (.fork (leaf 88520954929177) (.fork (leaf 84122774085657) (leaf 101715631349909)))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))))) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 136903761797273) (leaf 4424089)))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 87421577519247) (leaf 105014032031895))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 127005338427527) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 1044890913106887354728030945318) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4571559)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4506029) (.fork (leaf 105015105904807) (leaf 131404458745999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4571573) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 106115691405487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866543)))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 120410416455883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4587981) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 134704470204565) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 4587989) (.fork (leaf 135804116164759) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4522455) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 121510733455565) (leaf 1178595087991454503741959667804)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 122610245099727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 141303956250857) (leaf 131407411962059)))))) (.fork (.fork (.fork (.fork (leaf 131407411962027) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 140203907735787) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 132507192107241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 133605898215603) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 140204444672243) (leaf 136905775538391)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 141304358969591) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204310388927)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358969585) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141303956250817)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1335331)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 99515533533201)))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 137998977949721) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 138003004481621) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1335307)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 1204259)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 98967723868206)))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12885450816))))) (.fork (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 117661971955796) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187))))) (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2727947)))) (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3580043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3793035)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20335165456))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22348431376) (.fork (leaf 23690608656) (leaf 25569656848)))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968)))))) (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2793619))))) (.fork (.fork (.fork (leaf 2891923) (leaf 3121299)) (.fork (leaf 3350675) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))) (.fork (.fork (leaf 2482211) (leaf 2482339)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))))) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123)))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))) (.fork (.fork (leaf 23690903604) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28925394996))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 17516986432)))) (.fork (.fork (leaf 17651204160) (leaf 18322292800)) (.fork (leaf 19932905536) (.fork (leaf 20201340992) (leaf 20335558720)))))) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 23019913280) (.fork (leaf 23691001920) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 26106921024) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 31609847872)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2891843)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3580099) (leaf 3678275)))))) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 22080487500) (.fork (leaf 22483140684) (leaf 23020011596)))) (.fork (.fork (leaf 23691100236) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 34294300748) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22348939342))))) (.fork (.fork (.fork (leaf 23691116622) (leaf 26912342094)) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 30938873934)))) (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044)))))) (.fork (.fork (.fork (.fork (leaf 22348988500) (leaf 23691165780)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 30133616724)))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22349004886)) (.fork (leaf 23691182166) (.fork (leaf 26912407638) (leaf 27449278550)))) (.fork (.fork (leaf 28925673558) (leaf 29328326742)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33354858582))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31289353161211282100225,43893531317140859200334999466348547,329669314667782341886561420658827857924,2416720113589386319141960028172,334986226650931677965469319433167835153,15659842670925289361162544214577171,26611551472501694385986224773140501,20771574467875787060727238515757078,43974660955555465882030788471492631,4714380351965818014967838674968,4476666847251496850742612987929,204715715923834479875035254791665913885,26611551468874179003327384360587294,180786690887054981592196098807461842975,2795589178279578608743152335584827031729545696354209435683,43567507215594198805125342282715173,42512821916204311943080085215842342,180786690887057399296261342489443831848,17525962981982469060043605337935919,17525943174941840493959206415011892,180786690887057399296261375476134842422,4536095224758256227553485590583,32886730854116157514563312765433374896712696565819,4496476306026850073976747790396,329669314529127012267222960764056244285,227315350190570389196951915106518372419,22068687851214777970012097658523719,1481024515603040531271712612258191841169480,180781498580256658232740009300354928715,43567269502090665129625028923592781,1355845137446244631239427649645437260959833,252573765581478272060221599536183152731,196739373710084838569004015051107209309,180786691055414826934773596026428461150,180786691055414826935007800800579948640,143572283387420077274761663656783253604,3169205089899514502266808701029,145237708902,110339657832,24989711405599679413259709092335722,147387617387,42269670743487100654289191162679405,2951377208353343733151826251886,149531234415,129667010672,139865002097,3347527697054309484932488564850,129667797108,146311647349,146312695926,3288099320137791868688260272250,3288099321908733349556975439995,3268289863133344097525284802684,26854801702185222375792807223038078,28337441763843861024896,2341300881777161219535163002824500014649492,763342679162451257886181656141989822579793347481964705,329668097554835392535778668967513034933,233962301564951795799709967101868380343,2206991148294064896001969964121238533673771585601999573176,162180745131974368052331511499049046205,128285187593028061604607975692507058366,329669314667782341886561352488838500543,3169281252668872079474821173440,220668398984603230484223859161219600578,108162495593456970521565434326172504088066832732362,225985960004859882678661500509356691669,200727545010068634460472869235045372124,1644360053834124851057981014944967000494301,196739374185455023761037313553412002015,24016036828635119678110564402598142,35569087906695841452332,28162508977991276932705237598983310464113088289009701030581233826856735088,28162508977991276932585511384853162897053842427513583125611019832936141213,3169205088866370713557492830623,165508114913033589042080036710906237349,209004190203027195483829063202642501465242642108880671530757198246,1455968616242903467996989919661,265862476172014914599720371987679809966,15543241091790735362952552682379858671819711891154377507132658845679295913126907908531,43162096766047774152942870219264436,271180036964453118732863071963556090293,1889953984902795596854414341509728800641850227086581403436952572411892440297640442,15543241091790735362965723950917884858913019460052924162280839058820774204333545001468,220668398816224042328298307708143407613,24990355211791360284353322327609854,1889953984902795596854414341509728800641850227086581403442997939415774924832543231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5076990939362101935757866463764323383191249783728987219636156989417092249330234592802529897207197871933275358568070059343400338719484300743216170651347779353895451169413999170159491556301768115062455879253509758411936930272117038216895538328792720958770434428830900500193327209350914544221790005385878463862377405242405767810754816523138038784171231910165898229745946588374553100196659848572276411170435913241810323218060254672248637718188908146487581283448793464763043068953753703208893914601206203400723778747119415892202570304707796262202388004379738451290954614801084452449014586747519759085616406417523701156302258356420243517610322898019937435184309790220580248044237391798045938839251303582597696102170552474845247025468908306771448803319283221541910697623273299600267790238072142512089321394149814446588082042622471530370775174015290294818328410070717187673710345944523665485665658569561898530418525512498100492681959533452400072653373119907732355727267961745180255590036975083322454943580346895140665613160642974514293029173053320087827358315853297523899770135594254156853684083159744439159885629603424670967871371792774198666155856679803215269164212159762947888221013684013916479041947122405857620321448711271940140789227802915048628622683120637175617304451902035281646284785688804144151878215581882122596672530041083315325802268237346320967445649550558602682793714834686813231586563420146644213842415415575765243982399843002418348763078875759773718830817460914382008036035355066231850011178867481141619311708872995976045981011851682043161026649460085871399997027337295135948399082669816644864388912813236894118811940812859024291538571741732434989057399643391730526187529670099723552993179964721271418566449485566458387205677895823202774573155429576214103177679451023405754579962747740278474201949480064354145955380349045321302315289749504464901671699629179562492474391926496686333833746797494538637203414161412091444520795334625275850120216082951393323638535818139172829141096395475484168653845744959308870969621310488764874832650245523267790110006986721154979348533044935640353085880580642959794015653789393631091763430640023571712285556996262027893813271771854366696553189670079428439741526365340411263220514600025556010831357146218991163543208128063682243304783987419567913926090560283140064560230403162640757513323429432894077414341687760602155928781526872112500412377602534829172034711818006473452025638676245164370917921587492236557174290524545786337459879989945594181458719095573048819684526424993430183801503705579258641745390073545220452394080668234004463201727215443772137758938687968015915970599103667103271080676860169495662418616085601259519434568763311887981748042008145179681268115234664756300017138601191101278227164882788845609187875928602071279697233560142324890284988587267119720793779655970402484482829012681511670632499308089921332656527919869805727458145420349745236765847108269030408632368190259068519125701166336743919176438559005071258559280895084010273553597461645297511487973688738635585228368511603477909173760331169817399300008638930969255029680193320831841991293523875188625813918648245952580072497998538489521405266271526769936042158)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2341300877964058310528334680080217579885210,43242750948432238402841872903017146,1807715528375983369304425462182405211591358,7449854708278310406377021324824504166067462833688515288913151793559665548633478125291494345397737714834576164,8550734043953544736032742409608295332753248561907445159628213578624853480238002695600391307766257816732537639,285803329829594543882776625237187826472,25962722349988821341376621411570476,172635677713470005091160899049236738875766528754189892744148040273587325432518052904926872533115641155921709037046861080020751150,265862395022569459364472591800288678704,334986226650931677965451236856615932721,2700651025758472944734267859712008238142259,32454242362093741088905258800255798,204711253397550640790729943694411698999,2341300877963929563555027474510490168103736,2572472061417549924420727775234531445439973350189055866126364775379957340174445115583594040457069775497446051731029988154,40242836246231324739646833957540667,148459852604,314022468434757267865205509585736739356027230640923248063925578676683523051939623087256203410591578193968825188324160,40891863459700451058728490971697986,289791500822561956476607493682885169987,2341300881777161219535163002771723456516932,149533594437,311059148824479106845913790120268010310,36348603640774365979220955191317320,34887794776707811614253449079100234,4536095224758220198756466627403,22068687848796335998934887491474253,41657524977320113908159717963498964063937754141521,2795589178279578608735842149644263346977369473755260228434,122047429718497046194311240301905140033911867413335,3961659608259324773984574608218,42594189297145527381072347183256412,35374632025900666463176820036080478,24015016763624158979734246875468641,4575714140242945341170752361314,329669314529129430118844100839923422052,2177964678688214697677821434996383518561125,1247607548387978124072618622084309247418746367948851154364459570095378077048649480077481484934018345571174,329669314529127012267078770800868201319,44542568424457712653901311507501929,113278777098418822272698911679437475072252835992429,200727545010123037155373195676716569454,41945152189828673927506035142103919,220668399459952862018772237913366631281,1807715528375983369304425462184607456072563,220668399459952862018772237907192353653,10544766670265815057580245487241964792448763014180277588855,220668399459952862018772224714126824313,24016036850396227171037260188619643,2733473160643470340087429075836,204715715923870748239973569215937516414,4555904682500627811459051950975,30830530399281991810323858977592194,30830976061325863755319076650914696,180789044280418483373714350468254405516,3268289863133308068728265839501,329668097554835392831448998308226798479,1137509385371621685994188157317080332076561649256305553,40242826342711010456606833787802515,1229689590450555690388159083839761693193773203970973958085259657287667742079208192514434464987845488645014,37322020676646714446683558369596312,1376997623410690678515672364753467167166164705389056923,305741587804222453912633502745214981021,3941850149484205748954369037214,4476666848432088471460024292255,1383005856507937219655295756560047774142849795557299106,2674044785497858175912212894627,24502874109260193320881697697502117,233962301564917944991317048545599984551,265862475864968302991017218532130722729,24502874146735860711267074377716650,1644360053834124834132871930343378427253675,220668398984582678007402633110841856942,220668398984575424452448907742681633711,22392612138036380899976930207601584,200734117808355358642840545602935657394,110356576607101797108096338200095887757124739273653,329669314667782341886543331485206188983,1205052398286599844072027396621919223463078095272965967191799538997412402802990122105979931671415142585272,26936099741556029352577140663915451,314022468434757268959031194102119417452563934241759365570372405542044321028297568599695988637874418753235202468844479,380176407275923842260080016913644009504578146004177858,180786690877146625427060612515202601923,2572472061417531538348482658390291987485988653094477431720460099966771154835825686389616959183113521854947283876693775303,1644360053834124834132871930343372253205448,1807715528375983369304425462182401990366154,1220730611481844473545929492585898333409929613753608513936099462704158945901251248723646074124316392395724,2341300879505531343926175861288243801035725,32453915510862602248077773164024783,42350324925871564904188193846432720,42674843479529991630971349867008977,42837340469862738669863241236419541,42999599746691952033254819246707670,5189572799381311270169442849751,43486615319706200879726026239841240,1214011377255311060914256987875782583246921685490331411340959733580921198980947065896768322534944238834649,1205052398286599844072027218753508806134435103501392813201359777177066031496226422115244812561857810371546,1249847293130155928283176064364877691696868013446085803899359559196341868919829641022862362427289952687067,1231929335192733494598716526120330137471894849468208607620159646388631533950388353459815342481117095760860,1227449845708377886177601819427603666244294550245312462540799430007050321514791731559788706604131213743069,1236408824677089103019831588549877443356781132234251060680399386410905488999512375341312216577217642206174,1249847293130155928283176242233288109025511005217658957889799321016688240226593341013597481536847284900831,1240888314161444711440946473111014331913024423228720359750199364612833072741872697232073971563760856437728,44623698062872319335597100512646113,45110475893359959425771834543510498,45434994447018386152554990564086755,138791064548,138791326693,138792375270,138789753831,138790015976,138790278121,138791982058,138792113131,138792244204,138792637421,138793161710,138793423855,41944676733798531495709248820712432,41944914447302065171209562179834865,139867362290,139863430131,139863954420,139865789429,139866051574,139867100151,42269195287456958222492404841288696,145238496249,145237447674,145239020539,145240331260,145236399101,145236661246,145236923391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 58781823284567965904098381967510897934161297503592748660578337758239906530354276547584464115867849913778320658900221194319608422268021985996537449102658450685603804233363525945334097408818712043356594082060812891172173494670606372666549991679421619494424739487110690150627598968836986490741605305482930992726042187273552403022175185331513630147644031895497771027816379178391188853937596730278333985514768117227203412703887954609808666099850373950689336500739071650778354914054011261915588695383581673233614587161189753745937836620944378820602306296803184962222948298678576050933287721203120708397501007906951430965008780868196497073545735310486744374213998233390933177162471291996664100678134969401031717366807420642783049109848212077912577155444254203979589788762433355363562287522226137794529178052800220283699161153572206464746312755507908790289896828269515463580383175804608808686546016519269033831017743705579886003325333658639188953302655301394784924711653225478589896261513934250979818172411561850178540862714246942300679339205285730061745765205201633676223410083686328110971213610392455548977473644659022646992384523937777514876380722531606286597379879765737376573116401643615728732320164942684980775982253139803318790159274058571283040948117831109819845200453479865838130725329835141970515124496731501057658143176068498653717307248723714295734361038253549601843923358530991511137280016121963094153026434889817363117865829984119145528050680397989098622951791898413220875439146323809034455527879979016010881952194006495304728949180943613064492391843501553069158947417890137717860232807378307558816960404292217449195130093158933117087692177740850587268049124177386304037747127527533010057230730775174353290185499918833818359747934946161680957599819339747047105395646677852372320723885883209243008220857364885595448307383792417725072217123820269973965357926808356535721938814962683451664234021591634203650245796069164178349341845009501659009553465139964635575200384483412370253413228781497458510453003998227360293845467597549740134558246342878414805126631900310938949895299596377872058208906506890303337955167421942559830702933744589203372183243409078143034996588307198624970727606485321887383609918348413233702770239176948338195208176117939549031846687333966421397093307933143084756372198026260221729573212303798431233795802670503024500514495799085610545465338441348769822666426937754695201126515903956379682170394348790866652655486570463889272245222936518309279001421292915755771270583366753748102685023330284008992491740017919565815954005753107965299504874171146206904372066294407615111055683124620407236777672585875234635109604386641048151912629044051873319432509154508396202419227418204799699743765014637678516196688837220207845389737841820026212552587816512430245718981599944581054346765741956465321376816328580444890458193071867705552550098925156983021555782760294213998855747142019854518318943403073551324449676178852432882203212472744655489580122374061159800772204933881921754658614347139436186476812331502331191682911508134452588319770071140284625807699993587618987816974589629708787117957627746502530427851221216072749803014730496436136705812177334863531905523721976942548711449289437272140899545264029636676732938408804771666214712427098264765765226337600260560713369366838012782766666361686676904669588008510561334)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [145238627328,145238758401,145238889474,1211771632513133256703699545595214138968800039993096761806059744479957407109766904951387445041672631718915,1211771632513133256703699723463624556297443031764669915796499506300303778416530604942122564151229963932676,146312434694,1220730611481844473545929314717487916081286621982035359945659700883812574594487548732910955014759060182023,44218049870799285927118155486925832,140938351626,140939400203,140939793420,42593713841115384949275560861864973,142011307022,142012093455,142012290064,42918232394773811676058716882441233,143087670290,143086883859,143085048852,143084983319,143085179928,143085573146,143087014939,143087211548,143087277085,43242988661935772078342186262139934,144159773727,144159970336,144158790689,144158921763,144159577124,144160363558,147384931367,147384472616,147385390121,147386504234,147386438699,147385914412,148457952302,148461098031,148459656240,148457886770,148460049459,1238648569419266907230388852962035470306259785959912556224859613691522909563928836295957974960931917108276,44867086978116139380684467528078389,149531956278,149531694135,1247607548387978124072618799952719664747389359720424308354899331915724448355413180068216604043575677785145,150606156858,150607008827,150605698108,150606615613,150605435966,150606419007,150605370433,1256566527356689340914848391206583024531232949937789752504059526499233244533370123859004994907104774034498,1256566527356689340914848569074993441859875941709362906494499288319579615840133823849740114016662106248259,42269848960903835281478738002482244,42594367514562262008261894023058501,43243404621879115461828206064211014,43567923175537542188611362084787271,127616597381139409817474135336864093256,41945350216704183943947613135672393,43243424431337890851080237217977418,127616759660223279954587549687678735435,42837994143311386508185462827783245,43243642335384419916664407853503566,43162037289307330768059620097659983,8762595218031459531729805416698960,8762595218031459531729811590747217,43567685481380364176538565123380306,127614650230198544068040666104337929299,41865151564820039224544776565167188,43163225779453746131677400647472213,44217594224227918884573400583509078,44542112777886345611356556604085335,45191149885203199064922868645237848,130279922101853633253984182421229278297,43893095480028267547037878207059034,45515688248320401180953658309940315,44867027501375695995801217406473308,909406092319129688278444985940491231209407084190492588978656224799763860917172622716246868334683705414749,26936753373896771997326899487872094,37159692081219635016118158491751519,8550734043953544736032742591777971760016780029973375011404851705480807618753088737208352815610963987217355872,36672854840490146402280107889759329,30830976061325863755319075576124514,2931508511770125558515583161443,2931520601028285667213412930660,37159692081219339868212979138925669,26936753373896771997313700248065126,4555910727129671834804542805095,26936753373896771997326893313594472,32291636424574613711617968346076265,3169281252668908119266956416106,3169281252668872081673844429931,2733434475017242671953838478444,4437086614293784211702045217901,4437086614293820249297304687726,3763492480381300689683561190511,3624840776211147409582807520368,2674044787859293618926168249457,3941850147122770305940413682803,3307908780684068547398021354612,3307889435804919377075756274805,3307908778618033211142551573622,3307908780684086572792720856183,3466384448673483194015612343416,3704068939906147500674024936569,2852291226636452418628463629434,2931567749578026538715247285371,2931509719957967308410813944956,3248480404358026903089242707069,3248480404358026903088705836158,3347527697054273456135469601919,3684254645279851767947855533184,4714380351965818014969986159745,3882421773157893877671758271618,5051104882929962842485103203459,4575714142308998702820923479172,3288099321908733349558586053765,3288099321908679299764377228422,4555904681762703998716461061256,4555904683533645479585176229001,215350837716757361802056450171237143690,4575714142308998702820921644171,280485769175771770241808299742280750222,4595504256057592763350442841231,2733473164185245202239662986384,2733473164185317266431576446097,4437086614293820240499064181906,4437086614293820249297305212051,4437086614293820249295157204116,3169281252668908119269104424085,3307908780684086572791647114390,3307908780684086572792722691223,2674006099871630507778622297240,4555904683533591429792578016409,4555904683533645479586786841754,2931567749577900431328611144860,2931567749578026538715785073821,2931567749578026538715784156318,2931567748397308810611199841439,3248480404358026903089244673184,3248461060364195340917863093409,3248480403177309174984658392226,3248480404357900795702069695651,4476666848432160535651939325092,24014927634359034497631122274653350,220665883688486002845391156710414390439,329669314667782337311174340452933964968,4437085405367964597072870511785,37321971167507623768632019378082986,220668399459958907385740074008964404395,2931530272877618485211369182380,24015403004544226530929624579445933,26936277996459205673996728802874542,220665883688486002845391156707193164975,26936278003712760627722096963097776,28559851265248772581947881634043057,314022468434757268959131367389259703124700438328462280349461516459542286952396022245602113068378763715044936603767986,314022468434757267864805012010533689878660724254696952113510458981742843811819975589544267264019805336056477614445747,1287202962678927056298359362745851655836206944544625844,168823957093254055133703095283208956804547094123701,26611551472501989533895802172478646,26936753373896771997313703469290680,354244615838900883189965544579389297850,314022468434757269505977435610632320853413481921479650016078296792549165652936307192984831522538212703121258835973311,1481023850745019859579198114395175669470401,108163253709872121097190598311940256327146248869059,26936753373896771997313699174061253,30830976061325863755319075576911047,354247131342993247830427383323773179081,265862395022569459069324686621476656331,37484418632984506334753979539854540,149835186243698472433789243886847566642765823443473945018380231790666590168644776770030537097420575950,2814898823222011153470953464510555282019535,37321812696675042628810070742701265,372203474579307724337596985681841820883,2874788520043643710325391624171279861748950,3746884554131760994724474461358798584930211032,25962752094399687247816819930993881,3961659608259324773984574411994,2880193821469335973430541766318724724397276,28559851380101300345963122765862112,41378641290188386404907991969535202,30830530399283615249887734573470947,4575714142308998702786828014820,233962301564917944105729211220783797480,233962301564917945138872997732151694570,26611383109028836227647604076582126,26936109645077081523396694264648943,26936109651121710621469840138179824,26611383109028836191610010159289587,32453598578867518377523693843092724,2945653665003042088581688901435088437089525,28559851265248772599960081387230457,41378651200962698327480341269288186,1028112563654553311437989456457012125491468100991428653934700400021272844979757407420890609702958180439291,204715715834672574343773432228915320061,1916619174419807806578237947275339799303422,34888101768912445249923409650324736,24015403003335005581424214561461507,116933333969600480352114218839570596634801348809990,2918337352985941592883281858904180409832711,34238985495089327314007143192040712,10544832519685995402349798394182754131959970044217669391625,204715715923870747649659740058528388362,24015403003335005581428613681812748,174443973988401363246565036099699655027577094983116954663274222861,24989711445502495691966087917868302,233962301564917944991317059540984763664,37159860451945310204367207345001747,285803329859305104825625751834766808340,233962301564951795799655930503409702166,10544832519685995402344480995411874415589267173789083833623,25962752021863400093087530986476827,233962301564917945138891016524679583005,21262617125206299378102681833623481413350041777867158657003089799317606687200025438019739368104065882393722324769149187295651059682350371,265862476172013705378482625205320029476,27748455804794756830026510030837030,751327671079381300143742187551609514912241527158019367,2373971972710146969380657909356829996651816,36348613619248819002193903611188522,180786690887019922300633359198328100140,24014927634359181999515117696554286,36348613619248819020208301852235055,36348613619248819020188510105638192,3666789717468756055520180534594975302442822852179804280407148453795125,7405832655303098032860191660972618321080153553078332101942,27098388731364037204309181976843575,221990000517053216349023387114980021561,4575714142308980684023291909435,41378651200962255605622576806565180,41378651200962255191273814338540861,40891873363221060201375107441661246,2931567749430452586125570872640,2373973971095984761285114265297955621311809,168821191800840131848027118312841203506587338118468,24015403004543931401038843735184709,36348603708474949747400941826479431,233962301564917944548577176378059789640,2901980534962489597410538748409165874566473,25962752021863252519134941309998411,329669314529129426429441249515931178317,2700651025271695116664775025046064295482703,36348613611995264138558121526695248,1742442458414731581779862038066639269795158,36348613619257083251618719209002328,233962301257902770029004739477326796121,108163253709872121097190618865302575331717933471066,2931567749430542671314674816347,2931530272730134617810258924894,334986226591506925170187438473491518815,233962301257902770176578692055997322592,107672989922924603427946649144337168615704443799778809363174755,180786690877146625427060645501893612900,180786690877146625427060665297129739621,218001099495982104173155836724024448358,70713415545545460784008519118240854196401973908633625456547179,27098388734991847698855393933858157,2700651024622628291530767023158802714629486,40242836246231619401088478442165617,2931567750906282192812317611378,265862475864986437616253205729169937780,3248480404210543035688134415733,180786690857339584945564070951157765494,36348613611995263976402144514282872,927979741990246994051872657329476851238452351249618297,200727545010072261828227523482348885371,3248480403915305045320213468541,1742442458415276322546730454003616658527618,1742442458415276285070030045950112242636167,1916619174419807806577795081300183672395144,233962301564917945138872986736766784905,348928272010818129802198241841128773003,329669314667782341886561350289278375308,334986226591506929154738265362762831245,30830530399283615051696364278158735,341258444614200919313745958197302217302307576102360465,41964343434077515671559410883274785456876090745899158254309677809013167507,329669314529127008725411999445253887380,1484762178059136712309389044516303180361157172960597400,334986226591506929154738201590283113881,200732819238771281090624943554426344861,334985658654310537019091836544430642590,26611393006504373730557868005103007,862311080207371770828475226045567417779263266879826537581291836834,3248480404358008888690196354468,88431287059663199562113333663126607758584455468453,36348613544294680208219958858782119,4437086614293658086717048526250,4575714142308998702820919317931,22149421319798314014634923115419054,2814859607345103689718300023759741516879279,397739251164516792961963446,2814859607507293618933214021940750292456890,886073374391272416028185549743350066517801250402637243,271182714529760371142984030935738750399,311059148814575586827084950650304992705,26611551472501694385977413647635907,1030085803425866628615685379526,11683460271360928952060639893886409,52913508899135547696234004246241582915682723501503357337078114890380527378169626993215430628277683167550377137622,24015403025094932410672598896252376,7405832655303098032851550218666524904986008249998262932953,233962301535207383458027994200604153308,52093929536524157818336,11419370059213399684161180090642759595361342948,1211811549972367888539899718302992357436147542579381733357476039950615780476948240194986426075404346430949,138253991962742876746046859520825103847,1229689590450555690388159083839761693193773205377142841492268331542265389493195776523851805128358210147817,1211771632513133256703699545595214138968800041399265645213068418734555054523754488960804785182185353221611,2337505251030925999026462627310,86177519087,233962301257902770029004739477327877617,41378651200962255605622572242146802,234617179610039283159018800368784086519,265862476172049973448723401007897777656,271182714559505990934475874395163989499,354245183993966258135752028319805183485,2814898825899734948486219871193763530479102,218001829662727834747198721987784578559]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 140712255830695107233286665970334384143185143948241748050867022043418692436146308353592206013808435360065180029891106013065879050970924648704150766364016523502960653647154281336580722495037374606175205426618716439698056077784368938648676482721032417813173970083329155024538051630837799415735737705619445916483757323036667474228168531026057152094003357465984062359752578151710219692525739901810980899341847578172088341278510857387541795062923603656365178460317527172653625975839348294552588721355224916944006082849183621153136306411507284351828087985760459787952530973261266025920779821026368797687164123169536974731965515833173050028722934704989195755998063869323780015996608943378030959709772795254786726767110956782048909903165751541700790732321625404644346403915120049030594647880960048798923588141686202018142323141167171428874757344592676654049443034138427335557774137059124401898891353174454727928606672020027926354764279109544345152809107119875931556248723406132900351941950443609420882691474691097773330247248285176220497289065579322076312667207442088010565399701592539828445247965902249432125735875244823166472032350606189759116556804812940338073622333066235710994035060369255606123705320735946968582874456864089935066380742744369330860181774552404131451710579872156698192210801324288116095963064433944624966894938863673740371479568859850953091452425150826441617039433140325338804326164480838884411015882447411720616686407904571904166075596355887635088168808391115833397980132335021464870676458407328958327703515490787381439193722635242577276747917805488190674631018020285688137156638378286044357050028198079111124631086594706387932447034414473627987812916789661077790465155228864476791503990384779937559695377759882602599775722101593618590713342899991839289588371096243637728352254872295459055807197027875864443536424975231265214031203325938767010962791343538888650096036138594704241904167222136544448970433742756113964298478858385650709602328923815303058900676162553262471257839102392707421996393927286324910981469678685726510733669622266427818563747956335717298215928198233026410581271049781109950245554917785379256038395397777216434027436444863877621442176201878592313058887713046141088169137107505275687064639722603771259346478982316641412823434472688880426377061277620056707874009608342854164221648404352301261806802804093265912271582284698399313082139969142868027207021868754082810707233486450178769168846720285709703655246303283661477108059377484173511548434324785077380787300644977427533338393431738377053150620551003414556635058846605331894409869615795357005297143652476707424157836413472668468571100196391284667844039557174924863375262475534556159091500793072919355189133904589188333796436476127242690764817505339735980131869135217234767022499170506698982480522363540159836597679046464362536798660528005935275209026600838711232706151175560440503702807062147356936720438924236045573158554861960548320343748824118149609605619123246136756409003649353197824501544085989708774828495763923226939181608861311460657940369772490290866102870494709468972429221179502494473586491182089610667400964175543060443013429668067787326062516978562332675800812976220302838395699129200627391104719819927827291990256591175358741138783345275010623279797698443681046997659507233393859286297456879606099952550961851624338233624717867374398517856113741138420889625682481315325989631655026039495117555415548406835865784561648222393335781522966754923572508135814979075308086744963181671248370762474791815365459258006526005882756630687713363648624606728944129930785833843725357271061244918758441184331165921379543169732965858339054921034958036672209121453521362321167990945623347601504098156928220270305713284653490617732983959954004986110400693018371317222161313559619085736616707966011571093670528710503564712312190430833858931845707207638967788389667007232937143104514219255166314984417671664528312596318219023565008098480121977696843591430895567657372284426641238784610335394407455787214348587761087697852137272435895854070433609300508926891877166744846907579120292148872458879210125503136167358364689733045715319828489352559880062002675912697675686577184415239561865714368542544895813784848527700099510335849342525919947742924954502031875174)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28559851264039846780347651235780097,7405832655303098032851550218666524904986062293192180733443,1238648569419266907230388852962035470306259787366081439631868287946120556977916420305375315101444638610949,289791500574969112473386972039515608582,289791500574969112473386983034631886343,12359444931795062369231551683891425975735448172709901112841,289791500535351403996074101564446774795,1229689590450555690388159083839761693193773203970973955089911828526964111791386604906804761778632366593548,66088858179353675268031404005543874539000007140844163016267282,128983942544662694295178733459481759675131256477207,180791640716103037802978328794078909977,26611551483382321910427464744834586,16588313339014498463856757957491305734349544147656529305284572613822879254910000107326499358610973,3971604240612295381216374363679,1742442458415038590909604812374814252602913,36348603640774365979214356245157411,329669314608361218967827416766899295781,269408099157023010857464874322448136472502234062624295,362234832558000212017263669949102102057,3307889435804919377075757356587,312389269503781738784198393634795230765,285803329829580036330057194135986017839,4437085413632196007489959269936,334986226591504509679803576414528869937,1256566527356689340914848443100437357291105830505746049000679677942336674808618728044003453699643379127859,37484418636611283793597867063973429,200727545634048443732645679314963469879,353584951521513355536728045205090014777,36348613544293647100473241506715194,212686864563104973562573060438513391163,334986226591506925170187458264700819004,206045106109543777319787973784808134208,24015403000916416018380011912566337,26611551471292030570492455897830979,904032306555553959089378854991524403604803207920096840,2700651025758472939898859693068292361459274,24014917728420868575359661779752523,2700646372324623240917706738804126041773646,122151212623,24016086405474498940258565040117329,372203474579310141894088338353777874515,24015403015424706445376282910922325,289786957275600183955413390601866614358,4437078158896686718790319642203,30830530399283615249872344632399455,24014927634359181999515119844038242,25962752021862366931282223063635556,26936109645077081469344695127152229,168093117060717443690197038956795666505882535040614,1236408824677089103019831588556211259002394821635161789842494747991485317921384301976005988515282761651816,27098388727737259745465289083917930,196739779833647096794409754901029820015,13046170502201543743410023302569245081415803335084165371506,329669314667782341886993695853505943159,24015095995414188626730668753360504,4152127990820226573958276153550868164364326363594021326639509989856890,334986226650931677965451300636611843712,329669314529129430709572300759698511489,329669314667782341887047811617607128706,3288119872614595078127415236231,24989711416483701102559725712348809,2700651025758472939898860269590617316038285,24014927634358739277657348667315856,24014927634359919941346655232824977,329669314667782337606862684192157210258,354245183993957794326849152608494524052,180789044280397931634582743388680099478,24014897915335315691232747059418778,41378651200962255605622568215615131,329669314529122172874523561740882941596,24014917721167018437698118224189085,180786690887050145888953636101090940575,4555904683533627465186666747553,348267877318712142683245419468543039139,1377018815095212671564847581162046186099149934054971044,47489407342369670171249490091539455781507423507083182270669448663978743465,3307908780684068547398826661547,351586159847331051444157930458828609197,314022468434757269505977435610632320853413481921479650016078296792549165652936307192984831522538212703121258835973806,212686865157322237048653658938628544175,212686864563100137711684613937781184176,354245183993957793293813470082250151602,1256566527356689340914848569079516791403791302894767144468591365737559683103901101003955484701023451322036,200727544534682733232712511959215609525,346274602856122751956330644648507905718,180781498580257865239828013289903986359,359053624936848659371366074,233962301564917944991317048532981880509,2703702151933648721566110947006,220660610242190476886619678899851105983,40242836246227044608562604036069056,24015403004542750683273349849847489,26611551472500956462171267321206466,14585825492838645261611422788822298398610477826817559862692544162729418176985738889063509795116741,334986226650931677965757552016664303302,162184233775764140360870569237741704904,196739779833645886687998519554443843282,204715715834672573900997489475398571731,26367786158194048610117759833052884,22068687851210498055109441380161238,41378651200962697913131583367780056,2776874275948842391130282371435424523884249,181245383063859461870531700954049100557894309811930,880289410670818233541198088071084385806796506402368630640861357537316210175103085035017576037474778584795,311057201703253636266724231922972235484,311059554472671179879322269063951554269,180786690887019922300471196623978010334,36348603698803543262561294213355231,233962301564951795799655915099240568544,24015403025095965428340726094665442,19983809010063978008470333803460376989959362282,334986226591506927531406708697816897261,22124778550444591446594294754788921208657581819,271179956122054274515806374113321948925,22124778550444591446594293426587290517248579328,36348613544294975410161736666748821,2901971893276794588750624522022908462208918,28559851261621995177147189905332120,29695695911199014045085832713803692,289791500822568000662839593871653607341,69726994941178792305619365190102373477077024397603382867687461931313928445633707910160018979084670894,38332820853852205549902955567692100815266201691247186537293757199919780738747555613958040437502417643561581385647,180786690877146625427060645504041392048,2901971892952276043554826052449351789287345,2901971893439053865579837921443282954590130,112497825749077833014131803464053098886557636612058702289573812,329669314529122176121204561909292472245,40891873363221060489669272447752119,80354307758261902962863939418819371527251550994839933578385336,110356576607101798486824804139141376371162039457723,2069082299643563028440709961457790699313086,69726994941178792305619365187893652886424041081785492989668291668745531751672648969073124605807400902,712446615883848514610726840565111874629337686913587147,3169243775968373949579543353295,24015403025097441311990608369850320,2896650335486922270927977336381814061733841,119857585710319015125355296985217002404918193133522,271180036964461581656322212317681588180,334986226650931677817895292068379236309,69726994941178792305619365187893572003288611288476425350740392465151717562425579098180221447763498967,3050580465614582504431130122201,4679299420636255572522057203599669425275874810433040967308239987949521517164765717699638733472501740544825337,12163171762295429529514670897309625116203947358614199900155,448722508276605136031365283524721707499088634142223986156363220503419545753599]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 474823646714733712886853614695576234937586510097056199898293423115436648464834528024570526566672377583267041923036317774018089254462066077887871757239272431311750332376234861900926177322237644592559156731864761401452794363363658219981904102161325632532948690792580283441936736263007702197045243146481950425550730751797676782339099883560540922897007605825376784044877733071839976918891715840137184507734952386054569588622191736521798727535734616165086810637984609135502366414699375116186650293968007999325292324823587478506729475805756534375990352938541310929989463226656974186413169917292158979594356352165165733370555173460162600339521005408971924008620945877549656614136775628034901667931928300660904883197726499785299926289472919004010231465694703988347501615895101270033390750982650450622711582877199350015485497115036278334988479879009274392141857873874656990058620593912747037945277276931658776665268096210630902004371378050940153701329588709095001204776548390412922536398016980851339997719094290299603966363797838791332991385095893367419936541581399947326325800692300276362362821444517657792284808308729147776751256319172030477926932907069228620103066909531649395180344488490084312142398132752808471891633343160166822540427892302884140125001783587682065196273888805799519072450348661831186024749477796687628035184913427642070340958898020575181186173024120296535118875710866564193423857743954598096457715661947226798848037965461914507368602848400828049901720216900293640316215208991671722049401386131838234586867810043574531489069926169784243597938183353113056251906019731385942683129159026561507646943955859690584796377563328434170767950960466656041192872919252009953861985813046595411364650875460800386531194885285898151451804310317818816158167602259875529096358694604503862885237338245574203244513781955156413855455733818740167763647444318664950753591353001722698856048989426139715661986998233016344738561806623884702344765973607257705965141737143721176420303472960655670736207470430952020673595325389036664569852907811749446960464620249399253616730265462513380727655806954744611707693826975375162399427153095470547637043686464850853087915565518947054384246530693383686664025516264507834614645980758260142699290190826753276496061575048701905427469485437791279427289329178835605275832584154110333157222035191502325548248660037829204904602560880296677949049754684636482632435911321430238480499713072307343902603090025223825548570593316371296932515131115754086109964480163244717129000441946251944030372546566795570881317036297430826730302497369182436519778944188961563951389550873343797912822098533578128526731893993643146512609178083810631600867091887407389538388418580950763632041620436859094323480128254475957055297209257345354467384188509783974677373589943580404975842328109327214836529425055941020384646017729579184034388401247980342692968428660195048360898263133446674497869032947571385763739176977800056884162159870605875860112190267739739799977510380601234749896500328619132670073897753665975785829213568203250450330172117944619732109058318256920286010446704858496192205441481946320585640165067658521252663585715105625560103471693973493462650359440553221104647249080744108528941470164367599648363568890543568704196564515289585484988818079721672880612640024295624169269125268084410791638887218596022422033777210791448930701657028416863262545129797714384988308784552638260509114067220476843057208363946)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [69726994941178792305619365187893572003288611288476425350740403368144596555383889623715168124827441372,1644360053833817841928238240636792016902365,1595459957349382108992000183049648198050710214917855456,27099666285484579716752877873043681,25962722349988821341376621411342562,3169277630613869768457377847524,265865153450081387399248813215248292071,40242766921589419978316412020594921,181244044981035924937849545678570439377933604231406,27748455873704414009801307895044335,55661182876506036890938361972925225726295194144375898094568521934838700274,265862475835275876673440246468148992244,33103002145452433817909320525551862,26611551471292030678585444024490231,28559851227771334232054041977854200,354244615838900884223001227105633671417,1287211000938231860638403124289886978999019771121834236,28559851265248772599962280142051582,351586728002387962581041538487933835520,334986226591506929155026502343768938753,133425568004,10128661091754713931938460373452482633747618378835245554050171832474082699236021943434094938664719380715247892,180786691055414826935007816193742739733,9926833213547587638916707952548089269157757092503342187749920224335444590932982243734855732448415436152871190,218001829662727834746766376423557011735,42269383506330724898931301593291032,850780496270947030184693008998123726528879874283497432058440030490,83125069013446640569512749666708272009999838712267655388591782267805864346601880322124196359266460335650201770275,200727545010051708318298544116743772452,271180037271470711399096540311254210854,103856413958156024084582318898874592576575141916157519776028969,18457473108456721304529490815711921254892554072974647247858330830125682246244807328887070179563827,200727545178482882498184913062997465399,10128661091754713931938460373452487157097121855922336720320153944586498692806130525867557262757315287703460153,26936109651121710621469832621758787,135574624591,1220730611481844473545929492592232701195242818876835631848453031600862184159316035309936091165002672740690,359086538053597608091556183,4640294272155848629309126144285082244142151055078512317858080159749894731558661789353107030973255652122491094728374851932,271182714549567408672370972777689913694,265862476172035466043487901105787509089,927990703253169466154378442547320940739615716728248676,4536115777825355249546074102117,2024940593141418269513764115998765917980896844160782034928893716556680691365411027386756077926,27422946905149826026989546490665319,37159692092101738334143883918809448,1043790776849797941410246898410396943361423343502609254321881311704200148773481249046284893754487826651497,484814970777868088527395178,1426203646406363384273394833771,21905774902143333542426947486849388,21905774882800077508576728058009965,32291636405231357677767748917238126,34238985495089327422095739714640239,21905457970150020451226353882208624,36835133924360283479665662222244209,36672854840491326993900825301064050,36672854840491327065965033857063283,26936753379942138965160792841165174,40242687689799242252896064964663671,6092103527612188071504907931761962138897527551534629863523509222796059005407604644003758292305537580398647672,26936753379942138965160789619939705,24016086405474351366305971874011516,3169281252668745956693143198077,2931508511770089520916028692862,197402041002726274903511473691285363071,36672854840491326993900826643241344,5159836853209985630387390552449,5268813058533514346204580944258,5110356733504985671017493043587,5199430377267353556949168986500,5278687557543279717963870378373,5229169955971864506967905409414,5397655544949697129464526444935,5516497788721093635854842370440,5278660957928441062175480715657,5120204632899912386988392814986,5358043881839388128300522248587,5556114288125048972284382124428,5437269626206829298261298420109,5159816296010221388152397011342,5318272621038750063339484912015,5278658539781617894542712936848,28559851265248772473837299709254033,22068687852418981315028874801879442,28559851265248772599960081120139667,28559851227771334232054041976773012,28559851261621995051026607250610581,3248480405686318590380841638294,22149421319798166404653536420043159,32453905642403350847580440816523672,24502874146737336648951355551455641,2931508511032147689380639906202,25962752094399687139728229582412187,13247584645229733836846057142770467518093040029,197398795728060430382278419822793562526,197398795817199366765743537970797975967,197398795817201784617382716648928156064,15577564092362419610404890259659169,15903310803448929840574241018223010,15577583899403343360427663064013219,180786690887050145741343654714395564452,168093117060717445231679977085205206027005300152741,168093117077052328071880808247320090990790454647206,20608393199860114152063366123438593359930071463,41657524977319448158416254658033963592196535982504,13731926382360396385415947527518626607452636124319827106221,904032306555553959086863776766251526758219632680901038,41964343434077515671559410883274785456875522759202093493273469692433209777,5541594406632738339785361771398362963347039696727289784263883702922460387727978865219592665613825646945999282,48552154674371923909043,1780496275981279939161550633389640538384986455951706977335605380123013504338791260391194335668,43829788191502278695349,330041766593454182076881334,27422946905149825990960749471701431,37159692092101738298115086899845560,26773830569670458128924066040617401,26773830569670458164952863059581370,8762595218031459423623622881810875,8762981469831269181649889574099388,3169281252668782003083959245245,15745110173908939150254142969809128699843418558,984800728847886252752229897879882612347094704056277439,20518863549987832881742584932883440613787703744,29089811885990478647358747705128378871091173214416768031150035221471073026618210615696886463808530234465918241307890198616513,110355506171332270396523925940045996997198638979522,105262583033126436868710354741890553928132723007791325388052931,1604372926958157698836743419768482128931013011853154756,13046170502201543743410023302569245081415803335084165142981,707647313808942886758588106803519180170626963419207819733783550406,4640294272155848629309126144285088212385067927571701433231014384052218464762027239315047782140578813496337290717760166343,26611363294734209913816903898601930,135576197579,37159692092102476203906832300874188,233962301257901561250759077438902245838,1617090935334437791423085076573206997998031,343614686739080123443545956822555892177,2901980535530763554595362145580479464708562,108524213413721982187621044777635611778373124200922,44542112798440445962242664922520027,44542112798441774127815972010236380,2221506863867792269269239825649769678379485,27748455833810304666350919728011744,135891462873206771415914571138651512810811293996179399225965271738978479800377318808995561347278281187,38483200975587119861350442781584998045693661115459596117880119691756337264940615700681895798714425914572882942437,36348603708474949585266953704741350,388070205934956382462777833,33103021952493062383989320865028587,27098557094836157474879251874781677,26611551472500956498200064340236782,265865153430275555696502343447651555824,13069936163378012648173929256507739841480794166447669615089,122050105807928846778535973530233553192811432614387,229287383536522170617713290260260610042745242378534237710047572491074875798340388862040575]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 473763785194750401562826367092352142503839893320173624872630674558317773182627773348092150941047276369715190136171887649284263305637480534968167759619897458621383749182686636127298977853222837520021977539655729409046211417517148877344269479353377672939348091517738958797496658522369567103568733329332999491648924486865049829667154263850648150147909908809111119114698628702477167730110669655952332920430652388390278638669617360170919999263410255922334738709001568017804867346709523273474399616799444818043289094672554876059679276846922238603196373530787342010533620902737274265298764146333442041096987311932001746924377459484146781670130897291395773777661011273936363968952074784575327245890148929281695044503465470305199520362044306840624044094121628662936198944632548644314535062031169784673930534965875661981787745878015730958891086557674288910217946107064576035984644830041546649149826682042900658790694803644257510036892216472061846276661805435547822725139688479991020634405325662883477709828175768657860755879023612707895074511737545381877224190277031493921443213483026320826371233715278798621366184406040243733002363910323833375397165889766218537273481732129354573274286524894952727591079033847245673100737322360644113526034048314876920152734089299611415119609545284473179273155093809728096236563960340034306961363749787761529304293224075571710028237178502317612183738451533082125977314363879017568442744548048892612294152420937589543966925325753238262905432824762506612940524774061770880167613745113564885844469143521723772954369581294509477305574279614624627048086335822330672167716663502672702493183656607128170437018196079613398051276972810340237983867869462595364956813075155054261299219209908432505376609108864848631372258035802513724660388610810715209977467356162813358337677959038397326773510081909080165664575539435494356701720220503567590127282680783538253367177656902862378708733083326937175087228182012559443280371635622356041832223827601176724918061999546689352285188529467176288029581535214470028651409898406326661758824746262666045289008689903317691459386816804956659453595988598524920444819216515466316310068913192455622079444665415117821511322977299520604524300200207125459845303412906894066434511072065607734278579168812148326723246934991595291651041772208113819820041576346167801379774154065858841244981354059234014887737901306689557309897767730209630080988908617962339144594524463993294680450398933178415001937846166200049427424334319391228289994086146758270960877969226555940848770338508520010131801355974830685249963073315612723511475563430507100316110724412183744924523781789560253958771423271689597155508427351787810972692151650626117499980802682423137447489125638739465397883034160768631167964551854554931752154907676625438540885532227288825689464438363608798040272613954770807876720395628360741981887998112723003346536861163457484571561679816392482883459676016161996268304044659352582010347842740310739659225398526259064507984290259147156457865505557629421599097709073015970971858695341118842816698347648447652251809825873431868942559038060891169967928066641780878526330847460815706215007552198523751231325919138380746092140043054544575719415840297061550956640562886433910370143819125166781628573877774913766575799939780875441215635025824819487640661969076828085869687318984603959951791132707438733509276209438128551199575712366411907193713953504495396550664719751457551613342237869069043836)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [343615579244335682777777638743204764205,999834466600130817667909504981141722675341968474741295,2901971893439123215611988925883110001842838,233962301564951795799818077685403884183,25962128096456822658439113727318681,271180036964461581656322210144965106331,2703749302401941072917420939965,366248146241177443937855936037153725877246353743941162463675814670107202403342696199775060960436255857380920676112408045819108033,1878274002845335271302436026433290690385191119816834624883091604203165237782450784541551467229,981854341903915320165893668404780526834376466741074657,218001829732062149387475325835924347627,571203542558136666567633609871435611502904565613106986473115420907203965448016592147001477589960145083125,20561984040458467506681897055743414843471928059,364892720582675183632174754867801299711,4679299420636255572522056960714183041081423293242757180308930499298305994158135380875945550570220659943774976,20563209056980599978310825813054182803705535245,238303738970034001079162861200411679585673708499928806463347359337221854233042041330139829026452447403507915741512303656430574351,2177945404801116451703865372547618703940368,23775104373499049092356833955637188956036111124,571203542558136666567633876703451959225728978282335191717551441120073192283409227665092792696655394741041,4679299420636255572522057446544477546175448828308132366858830147578878043556048741457077775205321467668568882,4679299420636255572522057446499998909897164744741053162242367904974740710696359559795421130748281836745628467,69726994941178792912725644182081414705797317732914159362285970482429103941208974688499777808772471604,571203542558136666567633876672692697792145877486969158171926124972737957209537461461318344017566616361781,566442171894024490882161302133668549697741209608912957959254968332700286453955569770347762849187048309887189815237430,4640294272155848629309126144285088212385238389810542383242457029129385732027922639847992476775693196862499798604857842487,4679299420636255572522057325038734411276151392428693207419022365454338217856564706867433159381975740566313784,37159692092101738279995128829877049,4679299420636255605116125219641755561767915884889107187937647195437778873083933484063902455790195202941098810,4714380351965818014954951187259,4595504256057592754539315239740,571203542558136666567633609871435611448971508242347137235444150979704245296702441414995263988846135712573,4640294272155848629309126144285088212385282853972809512661499680387629068184538295522104082752284348574758837246639577918,36672854840489556052283616873847615,36672854840491326993900825030859584,74556815046993198241741012892356796481324749854974642796607645645994281648337524651792269426500976694534206495553,74556833403941652210716117593307917980174935589748158411979438449300143968539684421868700004338410045048327609154,492563410275784842359138101922522167350276881278817104799773453155361742107261755207718634319742654765200514954140483,69145772936282286484638830826438833322449731604356461348206012385043904681954011921992459914812646328481777556293,4640294272155848629309126144285084731122627985466314424985762652641748364991482714088081999504446096458279749513010846534,6092103527612188071504907931532214350366990769840217739338815087262322513083872409619448281054885893214673735,311416858909870273897789354411554434765502517985280142791344145814942235704490587656136350908676733418026368104674903458127649608,2562258202244863016082923635424721393210651049530066130032242400709166056313385750433887080314973962633309109653258450109187013843785,1426910080939540516908377453207908841375035738065205360379243000855475508197338145074110023232579878530655871933153244824671240330266509918182218,29089811885990478647358747705128378855673060119620215301422042419609323403487121029698587732476768490919509357863638650690379,74556833403941652210716123064046006820466009622940435899382371697094556235197625795898630981489348275227997608780,610769579245090014910186480140664888125240136359862256226364210762893558498707819985044607828818909769021979938102093,492563410275784842359138101939432068147647154858929537077235795940638722397455459221196642316156307713844455544036174,74556833403941652210716117593308155125089558434736970601576671855969140929589690316405794913938773303310147492687,38332820853852205950486095235630130716757345615499804936764847392792191086803881246071234426765752711454535031632,316820247726415549442518566416292371704287668218675894529328520741626541659958781793103037694937486527420792748483747174695410513,22478475410929869895910193110612321657085358238381099318363026465240170501925767962520130839885886044831900474064069764160338,311421651565644003200131749080217390375521377279630043889638874708701038373420533116717746214797124823082335139179841217806572371,74556833403941652210716120080106588392505418124230047813823364639982967598446556226986535826306814879116522789716,4640294272155848629309126144285088212324529986928488349776223844541150766195347426127613116736574059058159039692195076949,610769579245090014910186455696233172111407101138513995313826278145272834507472812351359215576243312608981505737333590,4660468099328402602666359825497558490220311579952452751052353182964251603900277192230846493238991288468072109191530126167,74556833403941652210716117593308155124184932737570437824830023535588766649486018561205478007380510928248326167384,311421651565644003200131755799998429590129761933050011151751114414975822435092440925791491757775226613365015262618199326883683161,2069082299643335183399969983785124686076762,33055370911573847479140838040271486972631441061230050270532050408348571281036914011277232437732315703389298983036879529679707,74707121772290723568281120877207336022573833122845224642565269643000239725630027126220059070830752907184736148316,21156363473349372698026522386279624798213213152948335362169823990270052402781372113161684283834868629448481789868658617588573,4035079456979229428606059330961530276297105298215720537527615327591515588511160525751096287181208553706368182665517046622,4650500623825052173574778127213422459082969646870938121105024048016655027825045977694776266307137828940372856000368188255,82524282463990809356903271910691930115082612493989414251041774771411947449104691912318004839048030663127307754337,329669314667792014031492556575431203693,126048834611683217756260560385643960137204018811313567445218718399897047293380764447088709006937660277,24015095994204524811236907124824950,38002967931926510251890912454229781260315320753015,2700651025758552178941706838402279394417528,45367538330292227634620260652582084147360992910219402501339229677704041446743968226641962306159140532262859505566962998680442,610769428864968279996142108457716526380098775853708628562187997468347524440411787050559331000036679877032902188440443,3288119873500074831258585701245,26936278024267008336379222115621758,36348603640773775629360802011061119,350924061353539424318362089001740213121,24015403004543193477223899436587907,36348603698803543262541502466759556,877108569188086326858592598543887985618277684290802119848149228427,38178554669698274121042819690475999157853278635896622846773346321845537450769864484688200703839077204010318431520658506750867,886073739766463936135585282934099888884527057478982558,960911027232220818239393647272359377425656651473591202,343610791872621556206735088097146543012,5120677323338031513768032312231,188919649393116098157382657616725556586112186686381,74556815046993198241716565973842119677412018594051448760740175936238885540037272836150045757995237005520885881775,1287202231928277182200142455520274339261030427176410034,610769579245090014910186455696233171881672880226857243008745223952422191613121041364065674579858997622229684214406068,354253297730329453048529564755265067957,354247131343001714000621606652441074615,4575714140242945105842244131769,329669233399488593970904145081876880314,4565831178013690097371721866174,1032592053138908919859104259491471934032402786784899971466891327900128897230913291400795044041038770576326,20562936876946727086981834513901300878963481549,1595404420867097256681728889255074673556724579534216145,36673023200336669805618211311754194,354247699230681711719838945666519899091,89397959636,2836646320513669412425570823782266377968597,42594090240179210680047847661018070,12176773166749205293149606638955310836053285847,3000299398637229291022393213908236217220515794893759491513582664849397678518328841079002213225660617275816254350706150466658752371673,354249240713598071790545723404738436058,180786690877116401986188154424785017819,329669314667782341887047864394165263324,312081881214473263988426725636931621519827791337315993995955163351154584610478881054368755116014882972705045933788747251201448934,107066489577455947733575308234805715739897082639289666769099751,334986226650931673685770582966497188840,37403289007864836555398599949196267,9171381261204932511828412091348095080017296630266249026541,1379929758037063703351712305250553963460317676526738423,6794665214058721271624547776003522243518198364117771773286446526241785,455982262980479187150415081545957398047569845835852561570008922555410956688383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 155197106334414616146075499493245154065930429324847297742866879727452696422731777315912804769271396679574278685973360640948677311794500040457236023894668414317930474352414312007915152527519635896156291786064070174807595032441958532082342509480092636613589387748407164540625429880766669413556652889351569690152704964735280107408732683178451524502720796432254608275770842972925529817031974840372452328498144138610618056938346642695074571969911157378020058883236682953384203083049938056259766214849943377820825325612095912780527140836450447232401309487546526155533300402221807089549407281851401803483299784939858604470672233914228206214577438778425226438682067990049251803361198770248141128182608655676416591651381620796619701176016989175816008241540096156477829631035293835924036988501898805868514168825823500790340603502474444128575558465888298715555254290309680674179483465625445102644674871455448810439503728698109096311863539222885835450888637605963767269683287122583516101575333621005842380120344648841551553970509334354615233112363384431980784458823710160193745690780786495079362311437152845566026025567454802222608374057119977500963726374312875006734843155442544601812100113400860393046059344455071442140624929031128220334980057688168226917915809229395585582668417442794321343012721218380032547654504497239570901982328176228770392733296444302390477928750367959040051157213292584416945383253684703912251950281663577832814980882278305637350267588362251231141360960965138313838735092158293241545768917131480717207051978715173601094552317790321614036676622360928055220778072010396901122395864324787185749924145902716202968228137124343674542845454264353633098231747346014438736337403144012453407084353398645380573481846408453323227818123075330791429641589624603307070641236815206907774362725243319299047900028318843668874161147759747278866470387362149621114810668963537968430018412960699682840932298116793556652300998543747542896989461131189482614482606090698717117094823937749755106565261793221186557578421037635901384523657990504365079324508119616368164678576821063274192153816738999946686981072805595104703749722992525393008241469030321156591459207855618414401034081526234893790316529375637830306107665747874861846056424422714821397102219705142909900874340204159996980427907764199307537227850950273794493437277824985870160583241740500156301644820562293358024129863158557897959547035671616942336954607898591260759201548723621536098295163027692022668444082976154468716035352681720389541150176086235598939312493692941004575142365410001852442513712802600025783228636996314357111475347655449528405471475274223889636507469682378040125715502634418009263079737620328870475028417219059292533396137948559923984022971453489209184352792522384608608614881129173397436520606091252022932801359927316564687264235213998515095528891325975860176279199585796556455855153434965561998951059096932362391930256835176886739092547042376147726746430702257522955201844545719236653363930728326744132344241430515266993937238845035285294814228084171342703888251702589046631060328109089977488813225156363578212410482134413881897528077339452160964192842405662794001770487527010302131907957540170872456625096180576967689431391609927480462550895485826160223701619708758998907655908195765672558364996512521932012)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26611551483382469574447648922147859,334986145461866095072833575474259827734,329669314667782341738987399898625219694,2945649676832276908182428526202874718395503,126048834611683217756260560385643960137204018811313567445218663953387164657852751439333410454622018791,334986145461851585602031137876040490216,19180029382980763326010922409612572752151485675,102284041571,816256639629020290432909235605494666645668139001774747040903241061,126048834611683217756260560385643960137206831100016580008515810869220212055514108096531090574640520637,126048834611683217756238322878965229611467869973168761531063319813307570077026923814939994500467105217,1032592053138908919859650783374706677494919438804553409884926960659908964034271737544729867207179474410981,1032592053138908919859286510697289823198133137722042089557700526754837739770320574120025930815766041566710,368283290338836777190577471385275141370930156298039768153444197998433408760066152636460593319544299262226674065388149633968086527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 117303755593731165323132772666748425843369892077063656592475671394728562417449844445094405697145176167033945916314089797664962579294735140708860656138085062449890296158319400106308886947395987307163118200330658124035481232473321247936935335353818416943777029164921994517860976597651451162661980496203017771429003647016095297403358409552567971930288840202397436240745964102396122656890808843139064639160889106902066105380600376504594098994144759612815048298008260650678992314070722355476630994112714167765136081213025581304906791119903540145749899140190020543466052383012471830723155323853769453390469267503739420917930885132408092577498557842560251129827969309807784589762528095486908370386929929858143276293935948354649388856871227031234577511041322896739563039344978718144901164776428488583073407494282154943280092388042007882280278595804459945379297176459231380479911862203075047256015018993241008707609077058036981700478075485971292455725058050611460263497159856325285241604021254895038193725344306027132844810027392492063126132595701399932594675933861992671804254999157970098185229943250629976012447938044795397999377690409595576852206641833121829545920872844965772974045955376720584963872176628980089821407646918310684892292649221824033776671248866432030201600207133329627507554679495384136298342565561422662114244969779084673429757720476304260792035700469981401730849872556311665837087074070494363888190708473878174938662730301665889604059088028077235627761109258830425743660746988988651052815669509034699690644797850152719573250641612829269960834751286514560488399767307465580926567233146899822842657462130079126908847801806400878782320146909060500328467424261860498190309841483912609006550898697777840388947351663079662124028504921676150416748319894546032758232736032393744043909038761322955536933935923600125870509079966667450050684442829489353253533538717018183603928326419300292915546276840697945304836614097094289721814963841975191530214808857459516074928616495112769096069828577608807350074812528374733997293265236347829340487458370276561391710195033730129295229530126629810149579468449732355513825038961613316668876149647201208987336456910995225539661911089563570908199219321735900808859749154224287928338045608771040881733554851965906236683954587000902451366560073673085412012779995283318569495438782333513456804449255170528423365054720324613591036186501880483374628221455871930979242355796538048701033059318716152911538127029793468671047500001169648390918387767706573414929430826302107904394678448302307010672918382762691283821181785597205350609296260727625576615031092385099586392469867071422096816478568145465047722426952938883962347300178904391741407532312444125768897444820545508681553469974060228692361751404031105856923594872344720016271512086704266142408769280218867071717653630129)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [517868493740256301359537969932324265931168408571846159,1644360053834124854685791491456983064059473,1921986594551649649267268345641602916654676,107878393347292429492979713992611684961533829622355016942952023,33103358707245695955364507380620892,2941438631404315431734333251165,329668746621656901094343174866144337502,1922051727291380289608230757603231918038642,8029210258143395572575752797456063657709018754,147921341859513336999963304438119647948081800191442384136507682510057881294345322837209963067525406340,2572472061417531565231162099058953879232239469529683300350655731920509077579297576682076736307794053541590520489756958342,2572472061417531565231162099107845726603685594319978929165969688710784921764184830783648749876160563692892676638411693703,2572472061417531565231162099107845726967936011612303129963368796240194716759636113105924910110875390518937230114388287112,38332820853852205650100690622474196199476174154207588940961643027884230567635715237612631400102356968488166334089,2572472061417531565231162099079327223299253206404544890325637501985474159248313005597018943819914052322250516227820723850,2572472061417531565231162099107845725753701241444338145938361979000895917207672968071653428638757605061230634138192682635,270789598507612958549341927816922437474522466362054570675201131833946818625728011486963691507120817658145026379956013630018920076,2562119433045346399023782289923296055072853652294796371421162940669465614843461855670274478950964780470630420678336364024803214073485,1426910071626897179159353283186757431432164857643975963295109146404945725377273734306502559789340137455055495914922977332489598778957762230591118,310051034606003403338239053503854794749013328978137099607331722491018513001298332299627520218513988116945978259207118101283970703,310051034606003403338294101950128040820900409794508910830799396294049546217567104231751008295123854112661549466236747660975513233,1486468365370321746775119793369729260953234,135891462873206771415914582900221314460460281968548012122390141305549102405993983315435608606685372053,2572472061417531545072639033583308517793178578108152291792835977030926761226300369997247920242581963473633375385519496859,20534608192822723394207033311280561412118566745202530722596456019322706076913100760309938472697044612548636517829975282790856027631885980,289791906470760073696248072816679329438,40288013329350044786338,2941563158437869562961677033133,74556815046993198241716565973842356837705278290871318155030430789374245262849698569092528079086060639833668296376,138078713597989783340287085127338935825813451399441224558815911911959055405193359238659121783708425915,190364379786527528689797573576860951731489330011836,4660468099328402602666359825497558490220126296326189343671599666715194945517596435460639266759048022092129684858679172799,1353055303008051119527581020855715185626376378377838273,89936666306,3248592836820578433420333686467,17201266187924727652883608269266631,10544832519685995402361097481243455565282529632310850428616,43242790587903889496203246774230729,45600675622578395651789,571203542558136666567633854467752322912798187185618114804427562351245638383003611735040857956366600478417,108163253709872121097180715344840718336929064066773,329669233399488597660252964229349908182,74556815046993198241696194121077148721798818426369319185372123277677078694002365113994846046606772985939202514647,289791500822561956476607513468725763800,350923493178663382704348382329758359258,225985960004859883121437423467369733852,3179183572912907672899575455459,1227449845708377886178269656352416550051171206782934036753286349976966102247608774237213109992790568312548,47371563053654512606958,26773830569669425111255938305728239,311059554472671179879322269065293733616,2941454345225658593522458631922,117293223019939310667490138593108784160215018872563,171152563114692036243418770301398226628950175732953320172392914681,904041075565377921905630841241999991822377204750491393,2221506862812869276927853693767829039095554,4437085405367838472087873822467,14604602643818464637656074686570244,40972993098104874074722926619270919,36348613544294532688310568200707848,43243652236486587376538973741850377,960902258222614629489396856794640301671396597836128014,60277676143728292216148523945362950550967868696688863946839846829323054667340453499890755847815843291086721228561,1829385139413307605231993329911465614250221697399689447350872750907518655533111341339595874071,36348613619248819002176310619414297,38332820853852205549902955567692100815266201691247188144452480816794744276313249927030287482146509859948855402266,877118412492851883641872908759770636015395602715381948600855666463,2341312180539673654330231167420891345100577,73524821064174516113362475346274931413321849449878716512935717,225985959915726991514644381635134496550,9101173711791161894738304946420550380857858801524930295024872688683290036069616331015756325107411633551023911,2703769857682865580741826780969,610769579245090014910186455696233172111422479775365826371030971166719300870234574771197620963654803069357556699864881,233962301564917944548577174166419578680,25111423198109535113332885581654124277511383157483258131881793,2416733410593332912086616514372,2248356640289046589891889733445,9119521700719082466831191513330973635568094840590298406171724736740268198553348818536122137740562866695675718,74556833403941652210716120080106588361746156690646947018457331094357651451111321153114769622532366200027744411463,9101173711791161894740791744853771658819262880444142482662664610831049795280614634603053428239932300185411400,74556815046993198241716565973842349410728304553637221065047720466501405611704588374490725235751961382280587485001,1922010519275993548615007686744275989667659,3248457433439234608620227501900,3288099322646693184499247095629,40242826352383154955394987140325198,492563410275784842359138101922522167350276881278897992868502944262809893985334673412807853053424902584631830941638479,16714488272805344376047102923677520,169496772654139063991693975364025589587,10794834846150292915297037800674564365531324244,2069082299643335183399969785582756052770645,999834471996911155712320305232785544656245452922003287,75909593931619380149980456924724749863731081384457580490103997156021192058623400988310607486498567859342309171032,85508105368150104151647735891403807691071281012569,12848960464113831284714535611809212740503681601742701698906,29089811885990478647358747705128378855673060119620215632732831950344464628056889810791747056497129707269553117974190943739739,110356576607101797107680383093341082296983585300316,107066489577462889866352630024235140246282740528980237018570589,1592550110132024382740481360176909799977499658362658654,107069505615490646057029528997785546528875578533956164713029472,904041079178468957027499746278451503659484231619583841,2562171562349097805947753279489888908007220475987396151569588537880840658306919651814562419421161796331820344020014779153282886639458,208792329339271265863964178810453554476621263441516178590828495431767020988192593411754641026769121134162687601049714824338750517393695547235,52175957023709096993932065607596510684005230287892287366354240017721447058591159203851488163697291319009669902871217272385664799430359187959416606531429,501750400725567733618488348520914382538682896722589313869066963654719098199568922427841299761988230029158,1666422261306548718330517674838715361366104225906414547299981514959168151552044404844924084071,2060145019929749903983484870504,1617136797513395282441248437478981676146537,14674674404379469239460428492884139133164953450,14318020414759203727827894992865140775942463339,181448059778648693757498328056246411116,234620424716309014562779574406723247981,315254382392009685904049307706637358637713547386431144946406496505700199998194471108241111299617991326316928799186798,29089811885990478647358747705128378855673060119620215301422042419609446009121085779846461539981216475552530656465160297881455,13144250228509732085025277803941118475626628276869793128304,14604483842678171126063670352781171,19180029382984576458630490180784390855607099253,8028758316631221398439829035508165547103723384,348930787247542048227791371861170954105,426761587546799704031469435,204715715834671364975213941032007901052,220665883638975654828929671084488695677,220665883629064880959728941110247464830,350926333013140101358080030046031257471,27016823265510902063684071874207616,36663613475681846271812945831373013539505639246025000904132392460279193474,980554908393378670689491459973,21294430418506025786934206514259845263562551551954648928952198,3496198979155406643385023733642,13143681514011552953858130199951982725437948920181880725389,1023782637246374174374468139226923248000974142375567248,341258444614200913996833975057638725687079334980984721,140913745681813451726148126357649235861,8762912169371864912962428359253911,1747759363501921314341154154637757568360345,26773830569671196034715811441647514,8032388858218151860399957738626972,343615579006593158382684746884321714077,343612495882255743783493773517729800096,22392612181561399754918322407317409,128626952999588363535025632936630347485101756391331,26936278010966315509361283783073701,370205900027974678770231356408006352806,364888988044835015278616128166884974503,4529338222706801775844067124030897414775528685326449535889307941216193780242829282002326346897900399977897539793779269547,233962301564917945434092967102612152236,377089877289318014866041692035958691412332083297482227135706107818104503883237724965899304754904111350934446297830306761607847853,32291636445128713828308099138690990,200727544861498903604052904536343158704,233962301564917944548541147568424263601,36429148956981105958248067685851059,1396372890423313737123812877299271225576848567775880428639297630202848939492367658955182822810822474333923748882417922762176202830353665181720500,2572472061417531565231162099058943931371017900685224681558654834992724425976373495695748967993219041451359949630654750646,2539938075492379880147305283175448910404803934820758990609391043807178157092337841636462239655269784529010234931512351847591696244663,310051034606003403338294101950128040820895435712160460088737140135318901652444921409861217442747602681802077920757082181272182712,135891462873206771415914561187768776575790059513256770838666215138035858857318280767602854150809952185,67492398958009507892192409794531872058093611795778043979045450612122746690357070855930912814433095867247739641790,194757403643077101867310871854712102150582258802623,348932491227475346269392866984326143937,27098388731364037204317985048862658,196734181541972067974628985725641662403,25962752094399687247816819125559236,30830500677841159234456969133727686,36348603708474949819454132448698311,24015393153007870083274670648598473,22068687872975442687037827812204492,4040897443360881755720910544846,14318020388172696730525442357800960131483148243,26611551471291883068604057329115092,3288099321908715335158465961942,4679299420636255596967981314059231184128871031949921976756340222602335665902026316041642063333300727737065460,947453124775824207020240120255926662111226,1355807917520780679052589115632393305497598,5003424393175777402144247445063542143933247429054306279065674406235272062405574511223704725204061032438849821768769708031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 13825174823175552162856702419653167459621755619564742080130595472510364155656635040845775279967880959740631434265062612986785361335207984087174349221267360443632279283816386094608492670045117073780421739231230414254188421233821826683249803611985292065636014908163863167569597607196419877784079397717618778591860564841640781299071352052138235024526121778966708987174365315964846904305705046514444373535054297838158613279530156874943920628943554701878699845274108343212764511055369067932354504343174111842872407713219064352416448971997003201021431442682906451115003796041592173866230584766216644411014210866515027598776948218766951823217030095484762983623335452710960135554864816212353786527916247508039452468763090922611191304892658541946686385885277799448190760386780200024913038958252928567391391602774430186520266858418510448280510398662656275793934146122942524908572646121260368009004940302614303665039241510267747298120020133297725218505782243689151422393107694535262664379185103507731271990684466263991168918635493409199770867505404567137036196017222664465427437283789662909678202694717666374108014247707639660589433478673668730653004858958142081567541495026719441793300330992825672243759606193443255528557407773095966921134643139047666456590384871922566724383370888927636558986280298801164161405903315539108429208047263973334040012298157556774311174605742442810542870641473240146316195502295743720545844123599174737648790600816575309144567777146418541955562145110858923847031803334817385997967182540222884140745133800991483589943433059266609992101614091652105216208535145464449612109286239685064978087181009558441889825713549444916914449769061369697968872185032163359071510503411722536299942134271706400861052721774202004503580787224699893516132462581788411941294420753503165963723154851139593127804901544644415271316136967507085790778549234334396919533569746603766880252529582770697796795983264681492056384470914017959219715902731561578676475890853827838858810210551573556594235592998383112317444724510864878625118564978147082333810658063448460898389542451245743039674696422504178571119235034012815954191661094727306929733492440518969098244876003620610308129096383882537457076497650630829500310268649619948354880410113088252176180033586166428106318993515247308644843714923673346788659271167414422697749434409999445613296742773733777874562447731280081304659309455109000328165058832201490293021134330546205951238508451973934909986487681312627340314423593662372380752570013472793353996247242360644354516248608283743928966975825035183254571847521107378565129107918588146759981592835220494874048674784254841916701307556862540078407724649298238397175925331381440591973109986304330812980896307651471830775838644631666302532569064355153525449754023088157710838866738667785595612183604666764045583034879169065230522640563423141091859720000384100847959348181602175621626325533455245925986352745311008330395632421465924681022358756032073794919429504453730367287226278975189640322180089370653722103650406069095483818432097645496389468469410112398412026935476057300221843759189401198138258834928502040216818714128770046711915952458346189000709891925442409232256398379623878302828915982612798003403758414088788548804848996618858025055180322217435708228222996084586812366737224173918832921316165689453420371728383344964614918453209813713568548861567720723207873352117116726038299425575502939746192030216907889888765541937702009762102696875074030583104120366890120137875873965190068214255043334899114997450060464493972054385691068026432617037439613381887570653677699687000028735314506830944634410244472239289390109308318152683730274184308878983697616241300522251879183519718729288005092217212952)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [334986226650931676194563805780498980864,571203542558136666567633617298413468798490531285695541890579567082895830715245158253095586635877045084176,74556815046993198241716565973842349427011567102634811046487390233348142653570679968096429553800684133393371340817,433471974672437470379751209307354863755835338363546887622764529586939980330578240093813334309158290370382057441435670,3169243775968500065764688535576,5659072544369824283818531828531810977455436606603785494792800316467843855152968000364527607352649657100925263307702640666,3248459852176353591022632312862,3169243775968500050368572727329,121318909317378671503323434323914412153728417144867,151845287534672318014927792401017010903865047909032769896418403957113140815079869931922920307486967303136628724443197929003373736723608608806,312388539069637331913352153700063977512,2373975297808347677849115158994580443406378,13069936163378770895288750537315025535855667885306818961452,371650874001753928782809175265953134242598539498714081344899305580170776324165327056084321348390816339358500243070212493495345198,30830530399282434243902862874026032,278644593320595867425281739901218278747926050733860478624069801983688388485170,27423036036831769076487460338376756,3763492480381030438511077400631,233962301564951795799818077683256172601,233962301564917944548541147577282633787,28559851265248772581945682073788477,25962752060549764190503218990456895,40891873363221060489675868712214593,28502225811452361162832354720013255841776448675907,233962301555048275485426931488470638661,334986226650931677818183599426451021894,4437086614293820216304707608649,1017796326450663813898155357799849828476367701811503180,26936753373896624423361110571655246,233962301535207383605547890398465105999,265862475864977976021049838185816268882,314022468434757271146382092176249970443709023926346727195785970628192070846869609822500710550202681918988666959667284,329669233478722805394613746869342838869,26936109630568790988305223232168022,271182714549602470620318939583949316183,334986226650931673685770576361911230552,11538982678284483862968616791516718136089893488126501885198480776536343385554131092169515302679434644500866332387549693916148283964111470346876592218,334986145461862468295627003542128828509,25963197756447100751516811624718431,1119553376611930238258924976790311678721527968246210656,24015016766041863045010915011600481,149835186243698472433870807655237638822337940615260691655910407755817246267918887760129048275377561698,1252389994361261591570544992900283451416677,13070103765463135331502226614322835946057890073998031691880,171945331492989267829953048206746495712908455420954271599099486977172232719746309657600682200400294967999821871521344899450849413490997829739,32453915510861569230414072198471789,28559851265248772509883690526351471,26611551472500956498200073198608497,334986226591503298392764623382986367090,1508709613137665801481694178977664888156218617128165492,1256566527356689340914848391206583024531232951343958635911068200753830891947357707868422335047617495539830,36348613611995264102502930590769271,289791906777793382988576456890967007352,2461072961177627450983056458230886516039801,289791906708468739755433353964437282942,28559851227771629343926026264125569,3551002427489072100507659631973679059530402846633327103605082025188533277965134491998789370253935189753287216770710610057,40891804034950016671849786357063819,289791500535351403258168309819045748877,1677031144685535290778904084764570642161807,220665883688493256400344882080453664912,1807694919825183767268497808674214804627601,14898705487538281491844028354570699986125103254,26611521761939866039092088924283032,9101173711791161894740791744853802418080696463544937848696210236147197130515688506369257202688611388963791001,233962301257905187880734042928320618651,58861759635148802806123765577677272310071588816921656580005631363255476386,62990395227597445627081692449363233528364603906470774506380777232812474430099907087812896898087663720139658903352604877827693203734739573103077421130940878732501161,285804709508816567281951479211538981034,180786690857339584946068480707029901483,5486522377953713192277177360387315661870833836,334986145461851585454096897308658245805,297767842768886324823052404841415876782,36348613544294089822331009730650288,29089811888453104034633402655895818861932035982437699005826132836356091741252478595815672998628913848778380040117330961866932,12163171762661072547789779237727159996821902635669042667701,7171536714892235045580014709345341901808195542800452347035116464349367,26611393014967002041812861904462008,343615579333458902830439810956124037305,13384332785133133340264223079007562226789305818312917050213220513130999730554374695489267721937083,1486422505706690100470352123051400514085053,205433652999538822841378608700695348002453498136646954790419770581864372969818524370349078126608603896577944687527605722174969726712533852368,1617090935334447697361250998844663466664150,252563705030939839641123597313348870359,108524213413721979672592350404514196166714771742940,362234426592839871549864998254004543709,2941448302810872348767730901214,45039895208108330088156205905210318526129268051240388769205367211490289116728249475766657468784969252005746911282303823093984,197402041002726274903511489084448153830,1508709613137665801482099936108461378678161753276817640,665273915421749029327865976665970459832025460555798220787633082548093763156618085381588497761647619842300,3268310416200443119517873316094,197409261451415914644217227184676381000,260624575481517563579474029992426404340490636119869116446658968211597579150204076954853744,365738202831140112394614941610132164352609668501409679778854364201994013978776975316066021818503172892786451978232177,2996127357592699807459747617222684079799449663481288896669887750670307048234891582596265129740085376593897946553713271189,621857556063563160727029885123437815431006039026973476709162364133464756641200352135124933606779769049028328190747032,365738202831140112394614941610132164352609668501409679778854266083367647861961492459652307105489251674279472141541829,62204911767065804056051131585633198420241850717457384010004914494273533134023079225600147483789589036950791797327201941498973747534250805789600569179630766815027711]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 22050928287042916215325417831831592582013403820134211366273089070990620078109885324412155292229629162825520265087413745165321781830125809270184550285034246756374555332897299240153890585474581595568979761502409705404221228674629319124205128340182481444664284583089208996585088798657037943526429152672189581214106173560173690377923985710029378437728172358577493462342983760457783001613015791365831006201094510153181524990493884265624099092903908815874352263388395155209272300152350610912012376998236477701794229744342053353108109514722870611683083888880592544680944988154352385200587585315697139626411438141639323039325908777171295118954221171923882721674065654561881275205088622134453916513031446407502471117627408328213399530670571417761500580273594243570248199638436602785065700757847218573423137814821220684602745739141291471778158453577802784002562800308818189858595666847366089452149695552775413937114064109893171434481227385210553249444163669267978631966452408762324479675155616650178027238923819600742519674570565835572447319339363703917294928761366560206158438662493292674650423205787565851803181528623290949287765301920675248762041162342104205502887654084000517536800023368420443943176634367317405556128742912058539865283069511588033622205488786264072293987605854119528345188208033821944048892120997273749514014485484439415423550305912912691703842303941400335516125374514177294736230575346549312530799817095298402121600454916343036540985760508519678193753266139423469986021568564888578627548833030694447090722419399837266994100384013476596427524275571862419025333942529289942136502879649775960945014224689894982453050564598837697514107640191293172460303584642475461275578747972366538548422719833307536491560970608655759096629922784218128299830605493190810130845756742495999438787881886688233210063288572236253849778627474236001553623210536108939708566415317315530721492932797325082741125017833420910593108768489913133554463442321129792434062122964912818565554147672739940993224721874475805809823898235073839987177521445980145892764507952772231227906840556191957299107346471741406310562095918260645177021226753084692999391005454361873035952958131907249996122817868875655529300321652921959241371933977015915508698409442327887235780770747282494663548513513086771137646321522834416697469509805159413847827099244787129797811876469720574370462778366227979435890092055134572790062556508877957476947855702111557289392872197079287034665179397982340158604161710247279316532661140863480193948249550532211137064068152212431933909975661968154309174792528468267298789953561133174171207768881976449104448311298695390819567298394956540042600133114295758851727168707581356719173458089560597376287446110533053465359923995529724875629404154168495954175410444792253979849174419387184491597437010724144908325932993047496800277585727416357125683907580433431467754916608418470866972579939402033843949082642661044433322914995455664271822924637233638008179191422520782908104316853895119078578753397365628143458964238928080279912534111800654688592308922723983974271438933768071847651558523559942287632777126220632807918572926435262169406485206981169956739767222)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [44645776712785658251295769239518153181351306820067024325306963614316116137470122362913160152193511135971389842081,180786690857339584503274565343962735266,32291963279435481220114134627099299,1710365358611881717087480804712070561782389770903987911606924366558742495775488354515609931010966578235260089893354483826277133881515371997012695,26611551483380846044780974320132961,365738202831140112394614941610132710861629905469989063272914645928477623398144350701326713834602836980055926233998236,13756569032941361911823356137491084407463715980541828375472,365738202831140112394781827834947578156581149537038246783743042448296959169858577957875975772920171819200190810792896,84177216092768515518060653140499360007950428124158444350477352049744167204732517622904981104140768193145146024921,365738202831140112394614941618090550503330721223238886346318427247170641414628745753815209077158368241021409164370941,4575714141275981034693186757631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 240106801830815029955171249451553400275139318225404447947340031122442933704358104312286183207904982755561188856223037173717535995513876626028484338615204977655393332433295126277290741668625787908365293159420822790590869254736450081969030692246435604577873094864815070634316867542183370507929100853419689505548889812183390234061643759063804430556549871167278684358703855009726576353041238703397393342408192983488673398521826665314487115925818229850138838853221339959814047897791586072692744869718382462327328884803571636485076836452024991507373983048507809846360007214334574542637597861609210283249953576450879239154492455765150593600211695948942674288349049204755870618555033499208351507618745247777344451437398436643632486450737671319501812166591634300982718724506704633323872385246753185928410470234395539165862502273660191360688614132016578071074625080383793713604319450835706006272487287389882338359060854049481673345737067192561682945040769916707838843105295875917552513752508333062016692457334106793669892660011328897170138639569796714677739852248335719756531276062526522334895561004906440444904835942691156520863567720547201384004822861493449718052298207732026652503703602490694393670053655214609954077643402914357174401293019390203158611155982682140401960029187864366057244599058081659767967003012964594806716323230417716658906100187912120114380018864315443712533698444057748708136040746685819509620606080327455395525449190001515967552721412118318065702622130098274991993528545916007994153396270200317690444181473413854727184658516326445684045951176294528141547679175971607088593004982354961147140719814355077129507809512641732383963735199447873298387601333874941431353355478577418202505422490821203368551309726425565455139224516448236976440008702620785059421572995825286276688485697847703904061668599333390085831130527329594570015192177748595382817120264350156631271510440258592364494422163698309475261719556991381158885540883023708101554546945220824726296876713685410942685788725790249918200367293544594667621967800496983026842881415150526934390253345169225169213103054318338064884529071017368681246681339248913756173215975636082475549687573102877161456328074307420758144846999569088042372213876605660164020914453214628236341548726555702041799712735660502290202517243323670237185186808935385699669242601395349689514474179419875815768219778836581836773842003473874194995005010755919238175522749686434366406826893044192785744463576123661138261434841168355485550120904716317790711700863246111850486599990421138406094183932796671803317773255813600921889986087436687707891462753741417509616849243648888598318787226681231201362472822281230365154734736022025572359886180957929528384263691421025618760666379922648782028670509074501727557067463313280881309480886338677)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [84327522815826843182192163732749976048597669319656584652363573547832432914109811226727910665326544863292138038286,26936278010965872715445920715908153,359061742062713834989265988,271180037251692686023308927341597303878,329668746621658106478640128922217882696,24096463359421587035885299504325711,24504092357113886854457438245430358,334986145461862468295626939762938225762,656327998529549396585172862338743758670783845955073560882726209557653773821119982631995799398418084507165625059222631,5449923915134968048252385565059225979455790819737351849149260109124077584386165218615580007781071072601941099,30830500654868174100515509490853036,665273915421749029327865976674114078836468280201553125242279269227333551803785851138069240114221076817069,366247485608863949864425246507313872060510401172644938368631636332216806692706493552589379213006914077333906144717674175656993974,2539966506518033779232148078191512762191260040758614622543511255723733571298624342292028204294893307587599354169433579803783823729870,7282936678689514770236921152335677202359260098274789532914,610775741820827213448576437693319147339193008271656515062754132677225112675627839391222695147804716034605973051123102,60768707277585154435440712419132346674587731593612618476390471538397139154068172382351158881226568521094419825348736912073597132083786943056917408359891,610775741820827213448576417321466442757960540809536483875292678253910492202550036300783516691513226279242166157026793,610775741820827213448576437693319147339183056394893566448936037007260443372244614132803495131680383308805492638328301,610775741820827213448576417321466442757960540809536483875292678253910492202550036300215510182570067327110688572286455,7992581813111625151893443474779322407332796164680858567479019680664708885169450485631992812238692944104984865960308672909610624743082597897384076799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 513990820786031231786920123194979577790334627656161767976329071218300141042113370921368644111036641306894687863034206131294586469734292282470756844562878758496980508264255603750863478643305602207365340237267054873845725563288884779640704796096484605160590389740491789614799638340264289385134926310892239112971427713857401432469358730299054557102575177034590872110581385240373872354416407441460310520129855002688222103716468889127347850131521257292376675287454288268785487087031697013777846356324987843765155150629577891752373505008820506013335654293047334416754642903347682462826893063266346481739461884110432498788338767600480738293282234867920048010947312168069301687593743596213971027445130909487225268487210664160130519508307378834677498264319779393382610531360490158443485434418917141040983992097255945096351042760241694631629219572649841967238852920797206396645861656474360328441732009919363053683647966263248385726770022366617602662752718692971845062638156032651181772743086648247347226673497127258844956635374245053238241838400707838801516431443404449641466124031768370835294942385447956913641600943274608608557434138677965918830170454714149368203246458130277811280667548936611492977044520629480844717088904699789160442371658988188563080150676811830186949283971945939057624272377607716886051762671105458365256770419407155013523341903350555836384700874602481779741861072500187487623882161446714378416317567644648083307222517113694554226511300609457375954938295049905705298617063318788302959634304355985311028834924132263568581801343716661123588849670253869007616493584004221673096181375399122158895367289370535774887931438801228195737935818141088556121408983632113386578401521123993506977333417278290965510376983192089148674897357255153141045664969292728490850462445913135942972333837176811946419848692715766584073917109909797922706172749287114089052101892313420108277640869424407564333824976247271049702465506183140675146064972176368817054528540593779480565674020369611325708867916238863942874614420005108452452174429556256559554390803352263886881055104404025395160147506615858404965558269587949416249945776801295486076913794034475171447642755188027268997524971868875812303858052347598580180905350324684112122125277761359733689651855924292251351318658514026800917996929118670414995214979439985541106232341557616798784543792582137243783350727082050987008150879852891836651035408763463417313283021965083502244385287132273219227765838415369840469895436933472068443781236102294853750856975031383871593572418983393465058081919150676661901558200018319764875597391327799184860875047049612210597782064197412822994740008638965641465961654024988804634265820019744600690451445301487637995302816809399405023788300549533079247707038545534921400945878952245519352649450557615447275687338990365354236383930833731045574835889622856732743613179265710)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [9101267782164025507101065178535355095159606345299941052115994793956537305870586807443857755415387576199128601,9101267782164025507101065178535379521047523958438187094159085549248402189877089212530487020339189045753128621,9101267782164025507101065178535355095159606345299941052115994793956537305871722800657117754798050835377006313,74557585673728535388494316069938795549009499427720857319163485872775086014486464421922511448477383603738967648037,108524213413733280138807388494685556780353775052583,74557585673728535388494316069938795526392862985323920056408048490419470598111733540399729713613445937083545921331,74557585673728535388494316069938795526392862904440787238036186902970055413980372934670403136782093328404078241608,197398795817199367060891443150150805368,74557585673728535388494316069938795526392862904440784626614739422780542709809801429918058632329092643182159701978,905523930361891940035624460296301687604792415161296468100355552115544876294902786805198059811052553032423620753638708314886541424355587878135784,150456031749071080591544321441414414110393102789897795408908510818668163579536677917773000967332079398488723647669336103227660034164433592259360979789868302705407764239110946007039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6199378975348350624604741577315910431713166057140830298519282648496030591215929462197611559215373615612651991172206752140060428615865788894333781232782291899776911895844151917219671959835007313746651880970577596575305842830385392106552468764393881445188175941365460647830053991343658373270554529799812884433124367574180064663356867248674819314529331171933042103940834973343921462571671637964347992232554063392217516585464891162885068865390374825088576990511270818881976788874332598128956970410193836407165432836798128764277825365745016887846947010572372083968564985021205399089890474187804205073107681830688702772081740316507471401647880518666668993712064256016335798557816723121988438365836625480712671866976354532466420705456650135632289930009820499501522525899148544175432351344104995942103538781568982666873551265858678231657178151039835744580184990487754308227107909836954909904134114080053414616816195848832950914029099200650662047942898604009244285704093227516153142410721300981842866760887057848313754776522273543332193475017973502052840907017820245645305494491692539489032655213980343509121831100526937057701211873624534308939551063838621780252996281836639801380030985405256824079759221845480993260481628294011764569371268994397827376055245082499714070590797488769900382626920653528602431772951767261010013474114695490434136674647892683263257682119176782048307265939565344996570268365320023263803094073479871874567497797204721584802604624772099716749943838387370094779066849494497263920095998690015577385589201586732772427175805161619100585897210324855417530423390182473448468080343184479320298793454156392158049526583922956141916193737162986781533510735772630551235849932193429316407687598204384382041145167920905689302961236310548154258458780990489862218344823517775125225035165270436622061175254714645612616189099287063365329935679908481694760227214503020518319905980324181225743001587323347076500926968620324846665638649655966233833718291012624338183032587265137003052313639134358981505496812952031608515805652805071728884928853567304738334563034111288512489473367654486674602853635543127299864315494751568585250565947245781866563861472953950404349535149177869228531791721398586900644140994487687651508852866466149730667768620893723055203819803048418769409944137524476503686728214703790121078004116178702298067517529054222794884302615838602532493580756642053860268826696438019740232196251428847703084930297082182161067355831019169986202983800906451524903730975831804861425067861669429797501082226301672481852125759915875857688805592212033869138417127176494220985438560865711593517642474107627014050564681392702845045867708571616900935932420211425162382499048835432151717423398095438774451332207057759575968347683714028511659627801905)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [225985960004830868458990729612585248841,81210194753631473306624264730726816264217319360541152983676668606852240170787234133805746385919781354,353595011656118440685056017081438382571,379785911426032944995792209628169326201313431621394077367594512005078524288503397383445551314326340789251028848458770768340298223,2700650360657697224210527417536525614098930,289791906470745565996116862691509185013,3248480405686282557185776167414,314022468434757268685624731268654069396974253613450545923184222810381396775198928032000373643451102975034796202371575,314022468434757268685624731268654069396974253613450545923184100204743047029528109673313350827126975466088424435460600,38332820853852205650100675203693123705685333693048162344138699073532885348535025394501580213683828126368391080441,314022468434757268685624731268654069396974253613450545923184222810381396775193478861588224847878279181891125618256378,38332820853852205650100675203693123705685333693048162344138684107024297733096692994225995230987531621976410008059,4679299420636255572522055078575820764854166710577168254899741712283239468707378649352440783492713180068686332,38332820853852205650100675203693123705685333693048162344138684107024297782097354317618964457648713172064416147965,204451309927573931147099140227364156626392426898898970540797321498797795345145467073853208833544285443322457315844407698225474046,38332820853852205650100675203693123705685333693048162344138684107024297733096693075355633645889523372325246970367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 489876309349966604715741552810603251764768029563657569941611586906489053951694243455262147153641987827695308148114953053759009376392182526590309409983308188591361416993775526141242575296105688189340721297533930923156760259156592045434061326750811682961378409152195500942035661664055659662837394210037471069611098199406328521272399806327532935467565737071844791217726927414712388021162874991781451733898773635501514269896194970564196103272583268896400626490422438362147097555109601516005116266449286309974966217462845998638784869150649361078660497447170789354425612857709698628659393886598479920924487651013180705430580378703109207618014606913086162258861439934665758254407974257846220373415156929420909105826608239924113738519899719143358290423963775499793805833983863230138708120055593575866441830098312878581226867922803317511408457713269317429762994865271924775576359237995747032895843979255387577870582608794164735338792067998057686306854690847674063683384883374931885071325010556542639190411809793288814913900201293722478762500644383498200261589690740572223223806987855089481690146153233596336544906867227057442280637633569974662178814880902732096461429258471143290738749304827143018126543201565314513437539505289118888514045843462865767649856998632449749377717952897083918626990105059577279766177352252277622986677052124198843248013254297805547574736045394506439622511618867563461851465256781877603392553776733881806993067365654579338668025641818656461503358544914518300869370358176229135723433895901016222199285533792474340402264816604241377662796337888886356632414664160338038098349586470138778116954482923779030602681547481256478868028985098919117831499972262351961416424367839477528744967667801435981402444533946817653909211405231373837253890400189758660854880831275501262483121225151357792414234009843397252191754403441038750887304351474964744514010539068613758674909907791513539724262032270650153231629439967592111413004622815153502000741439512894760945270414252417577573464897301497454736756764731532666585676225141172638680582613424872632337480136981117336902937103204685283115513561106613683940855825671025335650377840618948908099611816970542299229726698685985757570825049673055197382941126242457457331038595734366034101727067436534974647014547550630929458685522857240238561295330519732798750653543391510980668666402631100273333931704840449029157593738608577772487440255815850895072810939007088714087555172536932367131623455707478266588911833588572635130080055084453518695799198452776755468443495117767322690708190008497145230497771392442162969472609708922800619031236515924809623656582884400105124172256471263757930497818523722848782504827094097561873580420055630890373221851166919892260785205833293925070798396040559534924311116874724428266783373814992)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [184143670566337494187296301964597396834732108433126269444724094865382484711321235095885378822526162802131230418880292453141817856,38332820853852205650100675203693123705685333693048162344138699073532885348534360618274126323623060452321045621249,394058394784798644328440501676639831174503078038387958053439711293608257412401478916062460466455714488332001111812611,22478475410929869895910193110912768168302259330215609063076671736496885340737455456040695657046650732682034963242223199693317,571203542558136666567633676583962495709737147287251984240691126987700130457443682782280369078700339210758,38332820853852205650100675203693123705685333693048162344138699073532885348541006920561845333772159912018924644871,4679299420636255572522055078575820764854166710577168254899743539249619793522260817659206885169504300774304264,38332820853852205650100675203693123705685333693048162344138684107024297733096692831927098274559610283362789468681,38332820853852205650100675203693123705685333693048162344138699073532885348534360212596218853205456447135862073866,38332820853852205650100675203693123705685333693048162344138699073532885348534360212596218853500604352314409593355,38332820853852205650100675203693123705685333693048162344138684107024297727650845895495194898372432493906147518988,22478475410929869895910193110912768168302259330215609063076671736496885340737455456040694991783615732907245057772381018368526,314022468434757268685624731268654069396974253613450545923184222810381396775247929358018894143550307452333583832820239,4679299420636255572522055078575820764854166710577168254899743539249619793522260738423788159368082147692882448,38332820853852205650100675203693123705685333693048162344138684107024297727646858049208943195654127439202234771985,38332820853852205650100675203693123705685333693048162344138684107024297733096693481033541116011817322950598699538,314022468434757268685624731268654069396974253613450545923184100204743046984915730240510634513223382731751780734052883,4679299420636255572522055078575820764854166710577168254899741712283239468707378629540562385450702223637064212,38332820853852205650100675203693123705685333693048162344138684107024297727647522663206835653590579342732106508821,38332820853852205650100675203693123705685333693048162344138699073532885348534360131466580437270573149242750249494,4679299420636255572522055078575820764854166710577168254899743539249619793522260738423789487569684254483917335,1311039372683343257799385528234286044219840399352861304147303463426831495506930660762312339872834288171637228363801606016371099597452482850171416,38332820853852205650100675203693123705685333693048162344138699073532885348541006920561845333772159912021340563993,204451309927573931147099140227364156626392426898898972350269612168045085676074786757780199849663686816132012524093080425673632282,38332820853852205650100675203693123705685333693048162344138684107024297727647522663206838072770420189490678180379,204451309927573931147099140227364156626392426898898970540797321498797795222539828724375119739631153636907642147438071885366143516,360820133009094495737580994850667916023430856831638221797064119994864013193393162577810002727775297046486330147405058137269578269,2743954517935775133778099744984468770544709390895460090707601530334092448820490162529199779609383611821810010801865599518,3046561925524084734131683749336254050260931254832308719493857167136828559274961746726117819383152970941582236835769330207,314022468434757268685624731268654069396974253613450545923184222810381396775198928032000373643449774773432691290384928,1674865130926685643957036156742567171083406761155780366670211657718151538463046276907888683811460034059850486243403759039549890734625,38332820853852205650100675203693123705685333693048162344138699073532885348543665376503897563946552315142715058722,314022468434757268685624731268654069396974253613450545923184198290452742920977194298447939238504165075208841264736803,2955838529610502109082263509816671568063945579164780312961549270930522833582299743729566400576597262703573161571789778125885989300772,38332820853852205650100675203693123705685333693048162344138684107024297782097353830841133969713475092151032457765,26936278010965872715395334322432551,311059554472669970953502654434776853032,4679299420636255572522055078575820764854166710577168254899743539249619793522260758235666557284005511382018604,200727545010089185166370624409654504039,25962752094399687247810222055795304,610769428864968279996342393910474687702883626488251986403458943364027258410639876501648888805404567886672092605819497,334985658654325047818636385176176568938,26936109651122743585088175274863211,4679299420636255572522055078575820764854166710577168254899741712283239475353680946974971247271571432136616557,38332820853852205650100675203693123705685333693048162344138699073532885348534360618274126323622862289539394808536,38332820853852205650100675203693123705685333693048162344138699074994476319526449852031051398024245787348386818777,27423036036832654574369339227613914,36348544277681657438183116206025436,2923872924840597328651607569360796778834653,10190326326570015882742366035392455566747237110905358480028171014550411952082199347922757514530464836357133104951464038424861654085983468548113148647,334986145461866096400999148781347547880,1307705524235362103491457352333503247477071118604857828405319833856751,5871927660477141206390269125649926530934916109418086928752468119957510262917789868533216471714042746356476805,571203542558136666567633676583962495709758540051749741953179199553021897388570627843421660738841428995023,993837928415444603526005577837631785334039746735975380,2744207168724432299850856713951413148593109,233962301535207383162880075824964316118,112497825749082582939114511650876170894565322913915353217641432,289791906470754029510015992413751487449,289791906470760074139114065559625018330,980516218044207988565208050651,4446917597287732660918953356252,360836163656687777439311481121123309197449154437381775566846784796740428601315047112932209407809543996886150825011648568825588704,40891863459698679865002054337178593,2490061836630419317832563256694513927781076424633406600445565428093154761011657174460856240743797391391366598153711897159986090978283,66264523820229938293740,334955385490206925510021941526424410466883470568293468103955264933359067665048951773785840105105085730328544414903277,167103131484688678393587926902097483430007734761728675220345051568849207009045077038587958712588484854168481234099911561010245254628218350590,314022468434757268685624731268654069396974253613450545923184222810381396775198928032000373643449774647320907413040127]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7211246882897942931909827895485581927202942310816349044745376870037848730068814225698698665257436413642479543313241779652527201917625495080750509223120019187926872169365228336912406297648982053066362477178157921051252933485380186792694488411697694483444859636591452350068788814570262049829198218078997971289376282137475636317637408477541592460786815697933247374150770307253718045566752498384074096261630377767681263623539488318109555002025608333947735323243456105028904377004824783681094670139245687341195330164775389326814772786165803443130231466373652253083457165090857025921520478036759363730766109350241190752655727815928399497584393966410344146106180278420253520858115042451130769677385753628933496323727938671683924567895571961089164135539389074768154791308306379144815960287276969776991087445429316347146802566185402786197763526725160385565987663565134401192682574770345527183859397058390278832189798549497273123305343775934219607092735415787956080129734252067584630836468492666852602273275341771243722502577495952123869566501736897500812216148020258323989509205003382590136829955867142001817390745188302090312836949174334386040547964688564704489558264454161119339541743683401492084648731989105792184512747923208890976065269932314212206364284119666219390843097121952750612542455403834586034864200761124569622638188146090012899948288647499461944191450003388983095738955952041688331017819165367053507127646465256248154464314364866393891855403731923390794100903565848320683544897873777010967414973165907722112830404209534566427209185900279061802316031943530439745859939230052732385587704688526320209457405386405823954409878071867918083588624661942258072113537377085500538886344831956051414236192754906741894689566464856983906061647991330013739755025911516811639981565802214675335911659607006211977024559539702064075039747541548705722237243020692441807201328168223019491210775459947479656016628850544315514542994445885743912244467170946696464137537932539937218028535250007414341808393166055723396530116825452337329255290528258447479590000453280062522549805101466541485179003051207403362685053436371154257755595264650842459904763902078136150176490620278378371791644891999234689213300220771576371039377718971905773181833261410813498938861131304147027157087417504989249650066400825771857637880099384927373128643761490511711296905642515012970960694502601616380617287905712179827990205564112195565389056008634765360952695237550419979076951322180847604770572267657663759631236033283150963393338697240414140043850545623540103767248618223201635744608824793855679928980127065351854746302236701460998506293998596789333962636374799658631873227816642813131949313637100228606083788181518199328539924712439611775081817301234934307721070824308491890076512338509067433091015808997525966509003231229655136071302015078010175743908738245443174899085783960468330629663510154800070167022887486789729837247385061887997632418850481215148953128095363612888847931089301210884353921457479105783589054077325706075591542532178136378364746431967147501498422030)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38332820853852205650100675203693123705685333693048162344138699073532885348535025394501580212060352507300248923136,4446988934242293590981405944847,38332820853852205650100675203693123705685333693048162344138699073532885348535025394501580212060352496304864209957,3531181046468350884009047113428967211189343464393881529385,26611551472500956390102677898505259,4679299420636255560290888130821789650301009567927161000234086336942325343258056053880599226461233806206676022,656327998529549396585172862338743758670783846286384350413461350782223542602213141955204765190581887175864471584353338,1633829685685196940950222543824165310789280731607759567289803267769498050755831017545989729339,1069691426925276478632840244285,2743954517935775133778099744984468770544709390895460090707601530334077482312214817402044785879876122569823043258312404031,40888108580347525086672600283987354793320736153356136243158601676435433064581170870823466809705300752225326443584,492563410275784842359138101926998865724257706451409654054782861061891312575282109946620648224821569136264605723634753,334955385490206925510021941526424410466883470568293468103955264933359067665065285327398045151352065743386599544171586,492563410275784842359138101939432493121305000143052994197693083093369305019424819006642549738632089630046027163741251,2743954517935775133778099744984468770544709390895460090707601530334077482312170237701683070891539941699844653400058866756,3763492480380742175149576858693,40888108580347525086672600283987354793320736153356136243158601676435433064581170870823466809705210675834732522566,1747805223165612392653747998189517231205447,329669233478722801114410671000509656136,22478475410929869895910193110912768168302259330215609063076671736496762735101663784157552880094546564853012335958478733552714,33055370911573847479140838040304886215992180250622613025672506392138503382951627250191911399881955847778309584154275598150731,33055370911573847479140838040304886215992180213567334003629633755903068295013704227828829331971395619350732468267687082044492,33055370911573847479140838040304886215992180250622613025699472920823883307570462885155661259957612923144312690954832602836045,22478475410929869895910193110912768168302259330215609063076671736496762735101663784157552880094546558807055000254431734377550,22478475410929869895910193110912768168302259330215609063076671736496762735099105353427283033623510544440981103723122419412047,22478475410929869895910193110912768168302259330215609063076671736496762735101664051864501236595538689756179562001643492977744,22478475410929869895910193110912768168302259330215609063076671736496762735101664051864501236595538689755441530095914386041937,33055370911573847479140838039437117036724835560294494585248784520967677390328398118632427961106326123705815163876919790906450,334955385490206925510021941526424410466883470568293468103955264933359067665059840809527329947814311849875700671687763,33055370911573847479140838040304988070775057906530428654403227408707716994134051936136597512080234947306573309166334207175764,2743954517935775133778099744984468770544709390895460090707601530334077482312170215911647886932494841936149834174608550997,2743954517935775133778099744984468770544709390895460090707601530334077482312214817402044948178777913372695130897352076374,22478475410929869895910193110912768168302259330215609063076671736496762735101298408748220154364995643644833265203564750416983,2743954517935775133778099744984468770544709390895460090707601530334077482312170215911647886932494842674181755299562630232,4035079456979229428606059331087830983649730565695239766760778414323568703251448185654082103008401987332983921269146758233,2743954517935775133778099744984468770544709390895460090707601530334077482312081012930853845569567114407772842246696709210,315254382392009685904049307706637905109683027467628971185329227146313790033651993124200449924362263654731365333707867,3307908781126934531351048039517,289791906470745566143690815281185598558,28559851227771186676115851883588703,4035079456979229428606059331091905055663107936226481201614944522360233045281927904665157229473172522065159950893446179936,34888101789465955160890588653890657,45191318283739038639238790670101602,33055370911573847479167715797964164730776668257086739584375115125054531179104908674682745169204982041747864736315199025425508,22478475410929869895910193110912768168302259330215609063076671736496885340737455456040695657046650732682034963242220783774821,2743954517935775133778099744984468770544709390895460090707601530334092448820490167973717731573077482016849971098903751782,5003601702203661177300702533857774939006926278607315775807492414147881278966113776432559060209739958977666745474138352743,334955385490206925510021941526424410466883470568293468103955264933360894631407490543115207471848585427467042333764712,200727545010089185018760643022959127657,24957606776349820385568580977982091222791237493783705592139069141866999995297391595366890286269628584464164659607831807372394,2743954517935775133778099744984468770544709390895460090707601530334092448820490167973717650364210904895903937716354657387,44045426392711730436716430035481923342703962111925283842238338682324251674183763501628588346540679416635796993988751672847468,204451309927573931147099140227364156626392426898898970540797321498797795222539828724107505347413841142159595751127323266456333421,2889425781421470999950409191599952405231143745435374786905126604761603224427296100594655505219433807588956056089668782682811268181103,19536009023835409548869513395756072783359911682867092127930188898015787381440761853040008060860030253676335350602103614681251552304409712,1674876638919538512679549463524387154305890857362031543998900260128149208772683017338492541417967800342310914427486704560020775873649,1674876638919538512679549463524387154305890857362031543998900260128149208772413292130412413434697236225759935459878081687035792436338,41657524977319447509379147341180510025884494834803,360820133009094495737580994850667916023430856831638221797064119986636088083776824185738069671673096439528989378462397615724145780,11010214304339715011016534392315343143091150594872983334005,13731926387110321368124134350590634615138937980970755173494,160038985923259675024339053739536870632304736249128577166418879812844095469308558975434058396062607052758239249017960837993071212612573834359,11538982678284483862968616791516718136089893488128963143018368138310942460022898808076677945238467887505980823429575271027527178697148359226966518907,1243936319161378891936323978929743111175199842639814267581563844549610833994409100088227235660457133121358253387236240037672929528928121691155581,7689257229931328811899620660322660342817944812801608216108693062015452491902258856299057042572262603964479625748611577250184544379766510881944653651292033494142,5516497791230301218431796685951,669741501215052879916647627000404743662720,1604522732972379404910312231926406063919266147078843522,195846304571209691234776208689040940844425784274051,21294430418506025786934206514259845258726553107556761010809988,546330414350060317990332125799216692402529003939438540164006259845,34014232583082358616608751840467900200392389016911309017167114818950376582,24214229234569233277601902672418173485579842237483799769335153673978162458662847866994487601620129282469659815747319056811063974425635975,37105135592744901521736499274433304996562575338219598906657203126089553183439452532062646309735871291025572362301095515630749,5618724890024716337105978510817247043974722665117972348182327179102660656427629685732240001543749760837942874340243647646,33055370911573847479140838040304886215992180250622613025672504746633946061745585095222728842531450865042443950574412249541792,1921986594145951935965295767297415696198825,4035079456979229428606059331087830983528217416389536681876766276975372568445716363403826282071478570392831074391656869037,5003662036525649406346996603168910298665291901125062817454079156772067214311571637386459389593466952414993241075060157632,40891873363220765341768491141442753,36429673882246341224712476596776154,3288119874385482509203531803868,218668147472155055475162881373266619615,11010214306532814966112489215558146970086954993822895451370,303958742797632472250133047723397346434196207664395204107459956152510940193964806684053845634063214877923021653278741256330128638,164064978160447748082320806459295556820981083712937,3317785702564176636312214056362,8238818232178895006372636289683206028279046222637592776800230735520195988010381327125403887096763557393575339,4529338222706801775844887610046995467761735000102501867074920772392098216450187183246055284044331526583348757062706376191]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 605484733633918086468620339771029271136060762110340199191249641725857960354483359946052690321319924261585162264081711324817533328410522300094862823142265094858256475734921866652422182365960750171521977799499052669051923041294895020962937311779183418803641656762367500787494619882513674724581536695264714806472203846414261295038154165557800909532526486584629101971477614719025762375574250504747124204799883884473247822105211566522950550996758092429987667381400867898573634871868918838864850563264855235401363717988932038985581124665459745839311618382159018141109014978877814982482652100614471529399702749414037542307019915084940024119068620080207426222203451066898114242037555629601998668909559836514207522549078611541525089444156373403821772954450834971991482831721593768519937518592451139358979000414357305331370413150846838854257865334634100393124556592717846549277289945070826890742224826702036386969750765164697877724269399076218625576880363952955989147483787061793950276987552199669155665389161346051612188824822923852613924270945072557855813264803873554338916474853714006864056952236019121005629377720626456525533211891407866950599939466726975188304517268139697962655567141414439237177961443796420100693866845559192064018761518481773799859916984489981699170405739343195849529561590044493715916424903667384792152585301594101823918718819613226035480678819891047333807416780901903476164224222985540145619921868355359382655506472727773145034038112566995945287844981222959472318307627611819545575873049976541702259161681745018055648998404088522335654735799597167109894603254757363512265228723712205770386284665797873085152182758447099965466230918039734598719370951808083425503196841433877004317297656587282274292959408986511726038041743153436712351487310118138403166895666533126364941628451941659865813231297187876966789276108564851030162248969214147561047473294995342148213817923177616790526306324165064666588305087465161991289900262604989898451711186620340501149728361081804830242717098037895708738498432626012241506210705836061782485646921584212371789821971176181488024183039083730063464520562316330898282901579918842349945495361997055469149638027870428696484282283967340498746014385278410770549379522534595951141506032260194200188128937871870976155607176039781052441519658667870595988446357545188284674611025819128513054016957331000686493590102656442680360556680507065649538325164507766619936728402733597558199884242878920399897510468939564217544088309811289070981642183437920885794588032192761041997216908785920843141038361614608088099125707747486264725933580937264181759610963084672503594691039152182794285945018461792680559003457161640253180841729915805639568695987244946398448314802315781310838044646380955388023935855820570821181766169471556639998901863451390518835258950459139218570267617103528474959461334406385470598235515040905609724870279245132392238639780867263814916358269342080338492721895485722044093280254219772701744525184137100530922629414819888081164940532181681847663598483211687250311931769842213879960756322418798791236189596180585889887432271666380097606234196340013301604733991943912496111148207670078394688329487144416419631950627682100625147086423195953481387664)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [552897732264013889473626663281186807600318461691031592791583471076762790359591054309825965663680602285564152374210102,8238818232178895006372636289683206028279046222637592776800230735520195988010381455883257821520490168234127166,4529359155623857225501712007212439440723661962063545239733712217099326655783205897212746523085073918849535655908611305355,552897732264013888652940382087307514004132256409929811831433205074950420096409477495915796340830124425993205806378899,4529359155623857225501712007212439440723661962063545239733712217099326655783205897212746523085073918849445564123780853666,4679299420636255572522055078575820764854166710577168254899743539249619793522260817656788442982243313108758521,37104338720414120147721319301504986871904436677695395415553833045346725129589759411110903184786083033555277912304833152528383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 615381371598467018072023291820804706285353290435747694411471983119627533293122266021508122844413206438034141604993402242216479480542755768181857635990605481527300131721811896645143544565461165148693578676939925946939221296492551802450467956642399039304279892336578451936705107757688462192248110977730772204494855434285860377960104559879616415659480481920712875789328343509139815484814302569942839623103236018327634996092560771863333670229666022820529561533344377523867254213117967609288498747013376684369298117116023912640586237022376891746456118641712248422932510491434250851636391121091552855055548213558392542630439975742231977325696221002943358707782232797107550943922605456458263974546450392407976279046323725723898089357331704814614993413644721686880690585377458507515893898966536346317166031848805701320221199280555242777938794528560352988520710647452646434152071030425701535986342584451504777225860337933777964720133395857013922998672489814361482246960974902026461206793092696993040195928028207133461461240973479725732649006682166291992318448900420368775969766130232230583354573471252794557830509717700649273578202831751858520283528598964724960570276319869484927375470808651768665424037692116818956628180023046894327012793143288369506965046130142893362102142025377369024351960838887717815486796271416317960347517453171823260215660894196371181554372853636965032354762738005790910844532517316014003390603351519651623501057863572557296239353868788906731084890327673146126751480011680135614080065030257093988535229967072642145277962005976544058000510315801911870344583940242069090549207934931882766436920401823019152270581050220611192370400454644241252499745893192511655279699705211136367812504020612898333510388872902776231562848099547355919116573828742893706735591578027019715086511339687578865120092946696757367978570767201223055889824077892972046160007038444333915227925439170215944679805031307117358341626070819154530451956599086012480779602227080559343849807727626745627143218578293840115450310795476473738819995440511131349103736324406575035535966855641750012434110662668302316268030670944920629755053926270089392766239330008357783521194765453149487853972281102847563815269388250293854231009648156121673012967939173748895182564753255852297546821483975578539227262718003678772744787759120299514815194599716435978488895280337061391370015232171659227192484348242852608348489256353242205035602467613518598493173378572828676866173293813564350621571722784336552961007043522013298143584365303162042145547148850486223830510244615851617184092850456731391855276867915951779621377558580218081481647659819722736201218421270650471190074517920762361488207542240066041791581255287172718711924350899637610786023951758947952167511571027475944275404841465211239806051551941314987710000887805613)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [22478475410929869895910193111279927615701043775513555492914444683085085218485695184559068849563557621539736589490903285084303,1005715116232775269332597203330469485873907009599315524511746915957055174317673501846362779186616644776086,4679299420636255572522055078575820764854166710577168254899743539249619793522341967102243678230023497815535768,238974296841675873978763965274067557962259306456915610897070004540622798659625846287325450344626975015143063435360167697158615196,5376877839217897913445703403966476160249846494754877322418194782685345837493465052737775585181628470028644793694252282020,334986226650931677965757549800998056214,1005715116232775269332597203320517609110958395781219854547077612573829916223170314835962619091505358418407,37159741609703309695206128017846761,926923780370374721241079036158332763095409090203858028641846006293393794758206653481663000824880901559193567372052657755280361986682672600578130837713826303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 40751824719612871412886190456668107196113586677379625579169532455482224337302388850257446508742665532133232450754848737916788901425279193922503884468183798912921343248385520811040217435984035373882198918725298926803315875764689968198648963742324042949178651068874099529431276950430204720675307216676939224335408074009364953223872064629435968313773871540892763457962473244953241432446552730917852121053376528603787725817018666892446925728170768952756224296152012672507753364234100798300848258423628736710455462989008836872352672024370369343266717013817883020280356583752032472051994478022628693283534212062965721399878535430349001276371970115746055618531358179136062078831932706101057999045065382324881397432161455150925100782533143016639927304551130520927377228893466443911428189868857417884082503849613881454801360241148126418720520797892792602493090833786196484481393958863181590343194670588616821746284775581364493520755374009013339939995699405304972515652544221137556261973372717190273415942559549654035607119553245856027156727418554904790302168505585266433156950585243754921270391944776980450595030059647097979819328427662037239273583987646787089607144813515406598316486800524699499647644324022467084781624232780893479895642966204454324721106487779206913324707424955205315395921288393745891555417353123590687147679465052635152204840784561906359131287535782278494973895732142088717465804970986225564460410519264233288463050069902032128402684678725484966365282945507880551323909004219458220882804057485457839171561326179411137810313974145450602184842830910064076670802937334685935207338403104934221903261495036198706544479795317984817726698338891667824941611738460312798993244272309489742549339692017711597229620795507019690929500641300874284453697100441683539777168387829635126318423721579971146655683844395930772701901163827504310541979380456961982649711773500870730503893966033233191335312307631611645723323386140220303959855771232370541507641754833161633492312306687626599983347341385856457804483151133549982748966787849996289234379537174416071145431253508216856180319160229751636289268949047920836186007163922684638177028311837275408314214830807909251386196779724978648475247851176851996130084233587394383726219055396774158375667853908339952114370711118979865371163384744983757200066162069041307934584290297138305588551692152918536184874423164252876901703020488841202194084542410700960999775558249779957902711193381043638847948102933683509579133867977122686738739666181873161821461349290310622493248699347048573893750806387260865607397352549063693371871883894139892438278258343342329693214067603729565739578682455047012159962661285681644173176382864980095549351354344126334003779198305458523442443567435121940325429697382399777826344240565178891659898513466384824015174735152283987114982)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [334986226591503298244632217834930057745,343611360027686931152521571837562434186,395289707478435971803824221691705623288766936271033367026550168083670135142226903651708267290790443310223993581187727,30830530399283614961624373072933520,26043574681372147396584235627786898,48253138119926266089334011435518715711170876626732627357696666163160440567340582949525626868639935404933474529944,395289707478435971803824221679769319105911821436621624862900109807568249890444997541916656058514558331720015299064478,46359122283477600533041410005703094505310471245887171996130033567173248275667181158788661145838664671948596857755858530054815,26936278010966315509361283783242400,172635677713468772425578284677600724340908442919109089747187870258543449706558556097032155658551020438576138126911746482699874978,388075961733464935182217894,2902011111831505045450090534905467262808743,2582563900555343346925971928732777718658523361014816531950217028782602567955677127673450897175799850838790759638716494504,3179084425203376624231562457769,26936109651120529921753928060547758,38332820853852205650100694102522616297814704365686586082916953633958240601887566598107432638329967743178792612531,26527443219770142564490674372613490787251238013371831531195145607552498206424070777336836794200101586336049413609513264722614,315254382392009685903882421481824191422636603887816837129065837151213018068741815300347945651723662387513875027309239,2582563900555343346924604796779103776377087500108032404305643101128324035966768874248594445931859238577008981221881000632,314022468434757268685624776090907158060449361800428309044551486129781755886968012612006501089654616052556944000529081,38332820853852205650100680674916716753677597635827642717647888097533620302524393385186482421032626869061785072314,315254382392009685903882421481824009297427958057175502728795613401849137330463503479299700397235317734165473247998651,315254382392009685903882421481823705733176038567801398545603022259895996913523593179133442501606021957672881906365116,38332820853852205650100680675159565192925615958928159826384161157836623138813366587471945318442887397747221181117,4679299420636255572522055746434972233547336219879822649378709526310662465943908604791143402114794151032763070,38483200975587119861313772153542932828756509119007882665867991251844709201625327105920058283768986751399069070015,4679299420636255572522055746494258688525106927761361863945214678284411245199778235224609352684823060714468032,610769428864968279996142108457715676521750309387724684996640071387264568439529893784957378795025181732547587226055361,610769428864968279996142108457715676506922589364436923502351238411332330423420167967654855831429819656581325254668994,38332820853852205650100680675159565192925837057454069744833803893101937267131728127865922567612065870974407520963,529502791084904666620649702026354605753830243933673352158951007275321849312172047960529069739927571722679207667544772,4679299420636255572522055746434972233326237693969904199735974260996534147582368210813894232936320923846423237,38332820853852205650100680675159550365205813769692575456000827960863921157405910825342958972249989904712436134598,4679299420636255572522055746434966805572122097932527649132209720874051401835563274341505169054215831476613831,4679299420636255572522055746479437300219064279545332204627630797986469925365729387721952503457734627449483976,315254382392009685903882421481824069991004024603190432451819094710247018467415194473894673314958133378732798179914442,38483200975587119861313772153542947651048557246570615610054686944685904354653504452559429079913408044068237325003,315254382392009685903882421481823827157392496387016127599080015810691687643929783510444061121773105156975492113478348,4679299420636255572522055746434972233326305097129188129022132003119732023866094476242944518628466202404565709,9318686389029642881836388223280478967820598665241574388432,960866084049920204516600026977255465745744404728165079,48253138119926266089334011435518715711170876532372814022669426881825887762771210977797728931811389725756404904784,395289707478435971803824221690214321438681805823155677858398722259752195838467566743119127014505161537647652179653546,5003504428500863828430147219977525720288868029473957410591162240725649827360291358678266750755209313329533213135413031907,81321828661610606744223857843860779695913591249174794892313782375801981788407430913710762600780948776239023371248,336456419527703409109964844560875581029987527852378597638197870614847851630914349609203051513776949302402599341212449248899085309,2756250988770946327428832006642692759797649671070840365383210914973935431659340912360622100321153840698110232816504905493460526674943]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 57886362857417919659600176231641134213745925266274085477686991385631920314668916568351903531346336224124698742020262822868284188344504480011573078981682109862827226226697833591693366912580153524695786541726504931403260530476023458651170072376319964214988648741136092649427207412134303202871797259554982158026976795411331824346782945514047322822943990715927902358604295038705592929018389517640134695172623025873862190528095319207407448528940138082900786871586246158112026060881126984452761324816079907652784873554839665613674645532526158367422973028289639409358107490444747611879131322543316406850897941842633532190242989698469230026253805982682331427567344936391915273221683689966365432573765802228960167377438510078242111510319528442198242089341531591190448949549884059612681190795385565427013046199614918445435578037942568387691444054250698705518404542210390086748982794813530364899549341760392589517836203306417795397807885530756258526533070141012072235707182280299299472586144113672020714167932502009884499302045579915085626117637642877767252745174004707843568926594810900943011844775271139920263331472411564913609082099137777133454776976113010512272433908496375615253568780050310143446250831511689669341616461690622883493646504245306998785359485919681601894766159606402245244271675745929506923529604069281453734004595753796495225061125799483394059901833831905435271403645113836143595249130752030461515463690034334204380061790308207818128178512286264274770688753856060871852899927121785147445667935500652779182740352909907726889795101461479092157781213652985095659745127115828653707852311151455481422773863698193728145168046035775357444880156026761134877009309495902834062163500094005737106517834791785029223652494814338914556633420157521864356258000797243302033719858395866952233765683967061553341210122266212182067953720007816034230614222210540682693011446444881336887394357179838349578055600250477609332151029349545242492879601106916237514104895345755257932555046491778749164585529364511160273034123452558764766649290001323135699601013281708859331406026694139872512157989972434136329263765232299683702190225453605366111254977331513848512382828084797845789872025111967440906647042057635182760136527557434187681218364172213356343997124032905631666805456138310378556217707946873874033397293323006989670061949190064600628299423443564566490611050945705501109782213745297089482033406176117231036352265031619040829836656204761822878982510354070722654218724383544800164047721504973855229827286127189938134765063767982593028388323826950577444614863111080042688334353956639863832099738996234568510622180341419475989185109772708144465882828358082176104577297812477454340811899107138301579273201384554388622674846185320975864422405641111947547118282763014127331848030102046015606507154262524559078559363313542126945995375309025315951768049976743977812874154372213044707448998480215659346291068333723093656057441488)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [5890275649405061778483155692812343226461288629331433177742368830672605647920988777780048840760939666376602926,395289707478435971803824221679769319105911821326193683314251089208610329127632272134119012106572465215216417381660147,395292262766162467123260793604849613336999455292834618497333845632314041498296403274549625793545868128244378439366143]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 76623670790555994272263466259442208196191202345279470677296039003830197781987545459852568832767646289692578120214778684011653973085902047864217997122901219808062410864061624424751784306653104386134401231356222942338523926998045050398257423571376770420958472035786887058337763303840559469952131963143837748690626102617222680654765909908232502654886098505833557962483027377389729403185828555533707535746205929688586869086065185687596153771322523128632978765626273348946961924056691368705398606723528827124738612224777262176808332062119810359578431400107366716921812195292081735116039283577852977506832328626196447852061587170070276565215358511586169288850889165669545507064094556501120893286484011208141535802296993503705789139359924020435770634070374293498753948137082016400070630539951701833828152375600583442712403739626515974607253984077231268967878121614939762860047225364974951412545990724616103862453906945158149323605872299267060429909930318170949823837958030659084446880969742709042739418107873033971428344368673301735585930779961554378102208284816092355933992139082439762570787770293739100892107899771628580195477691559269795859874286341272903398547932464721786475216025032964372327874877919254961233863348012154420981809506740546367664631578643181763661977111943159832571578878736048867796033754087572837062842087019596383567574758345827603178914603898290693370620071441969062251683088376317222943793075089679988456939560725225828989177089213039208887053479712861131969292791513421522344984337304177596363299382679136193443605299005439806706677280793430048285374200558240134608590848908674362407095722468097214338232928850940411072363918669182109920199147778080183709768805900096796592526725986242336385003676331455228995792424131029044371957578179961353401539259250742289003498829248378803692976160322710636356580055924725471045232176313177815779019420425792849232299104793697413411570402635838261810827620177018522761734644008877138445321281824126226171670010603117833160434600835922019456545497193500260852695947613747535000824415723089784095133885406191203300285665813533775561632551915898701601406679738365865801382494914661608106983356087793197778853468774831874688175004529502870374841991762403076241702771126276218651721256134276445898545557987076074152069407473268799411402018403989155881540436850008631804274538270926589373384118484183845599976026779306501676353915807809442012324662217716120443202824554054284490335264996251349535669766212850169992233538290220504354105166620985093196215808366383432291134942296005662741324900911074363261587891251986579690171983946073265688298788666056580520328974990780091089208366956839866988385735025183529113231759498054160705522581710934150827522210950584953494242594310090613913282734499829)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [21073691127132418582373679915858117771230288127194725799001115054625365155202528587667325367841350770135463648862524783310546,719027789234016330381244591407756741511387772135184714079879007650464556630980075412603618256950642456309,719027789234016330381244591407756741511387772135184714079879007650464556387412885922794101878335580780366,719027789234016330381244591407756741511387772135184714079879007650464556468720798583390254865372632168397,5890275649405061778483155692812343226461288652369702232821287360900140150249968062734386931681121466776139759,13312114508459400797619088226869165059005857649454515653291085861878444174739458189343789420108188809408853253650824428112711880703419387715933812735]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1290622369906596290255670530170573501878110253763286855971113305859380021215356517824304098778099464467379472948626541273233915722837779990170305092197367085048556757149284284458396810010507612576959677820927127397443910946391777833758130873052177944441972357790799048470339104520827154400521624350630731175940408903750928830237700551339263366609285435502514200106308805093590722424549334539236253291418709855355947918757062496850264453536864976875577853828925383316544288703105011598538951160604426451685475631769894284042831174532618082356267324316543465350834014471578381399226880301842512494290625026933491121749354059646654205782354085917153233889517897651498070239873139267974414500046310388772364666492205516524076130614562445086414934902381854255053994383242137371202789607758220755764327666687790466506884199493874997928036404318639690197912627541541401193831913426086234251212496481630368312448514262551425361057812043608689782380114319116804465253367355315339838276595334922323505714559409012316775244079589369135240957769502680183602766807283848241988015699339309197711371752638648890841407139999653153600567180492124328797318292030312916757161143558902561620970895542981092292036298517437812825849863565084786308548607786319175346135551210322953074479571571848052281870706544412171520691741094438849311060307080447169703499057183853724991633603056343244526702798624485392430312697137698467884332500700094423406856282291195671163014942551307439886877663527390847093182374911385860962470548039158209591534116007262101750479786358380885849653183829695464057856667115829709669503747179698781379016313107875198566571741275028333366332741617100548726342668149326521695319765358283253133144798320015765671064895801057100515539619651640999137519923235479914752894075475869090938325576512394162097025463082719911637818356147485836546532846615335014365944982333815114431338423441450898007502223909045660777240171638774241273522184296715875782328104107498052790517621048355098583042015320253931131360882312328210022091570724805307690639115632485168957849380812854127143344090615508983186569679608625292783513378364673596376073342036037199915853065358253590037957249997287017546069985098537088115995582079726347869081416278915211953976753675170828198745026640612466343272674288077950195070981042784389152071118597374949710118186261227719214718092930396046020741757151417889132776318563600261880774924207966576175747751872704806633257284831870484124874823757867252354154439808975005691783963447858352552627887592121943841231954643582435783007823335516078738450351109072436125262621854169040147203967613569223275609780508640546694216300565580257726311210485508111009186364270430748238414401821697653796880719034178269183753197419694804987836054108023290321197575432148766856018779710448357456)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [38332820853852205650100675203693123705685333693048162344138684107024297733096692994225995229659203897091699095600,4679299420636255572522055078575820764854166710577168254899743539249619793523072133847975138365285598861834289,75909575574670926281141965753959547605278174565077902042813402531601285274259330589242417089457903226610522372150,2221528797671473092243369270112294766655543,38332820853852205650100680674795292538124404077825202016675025930222741545908287819312462526696831219857983911994,329669314608361218967845431165408786594,24957435293893302141979875516035663650682669299182003239843423034521215252092952523696396199416898316185358137887141572753592,289791906777763158809924283651164092682,1480962036369759653480730837909009407916299,2572472061417531545072637798552814136500013085601386872202725153262644407864131313994571791515418132206966222400721631505,12677856786576779144407816357917431345858714669367106550034,36665756832581306436978679590711146373297222077351788403636435744110786967,1604378042972228042581206238733214829042679740347595161,33055370911573847479140838040304988070775057906530428654470633857393822878444888093730876818166347739306387274688546627238299,30831689114788491701978873265043868,22534562638264919483735511366454109133989270047523001300414760941453337175820350018607118926257114432934188723885385908327859196734323107,2572472061417531545072637798552814136500013088315484860038506425666360875039584701048812743335477367284707429599280216484,314022468434757268685624731268654069396974253613450545923184222810381397444351964381653621408896374113953798022085029,314022468434757268685624731268654069396974253613450545923184222810381397444351964381491362132067160750562220011796902,4714346501600092768025738394023,2572472061417531545072637798552814136500013088315484860038506425666360875039584701048812824534444051459287204615451425192,314022468434757268685624731268654069396974253613450545923184222810381397444351964381653750166750308537680411010120105,314022468434757268685624731268654069396974253613450545923184100204748528731201886033773829691799764692010787223484842,314022468434757268685624731268654069396974253944761335453919241414350692753855552997613936027685540350745282397452715,38332820853852205650100675203693123705685333693048162344138684107024297782098019093905849141887468001842314721708,5406899704712899616860766391112574765947218477989800180535116613910482787888493406415012390856979532925147948080043243949,5366552050367791670147392654050027705410816824976843563147137561464535168794480262748924182211977379308961961017969064366,661253249304098706486707742355738712290200059966191325058851437374105542775665211101292280858884984300492480890124719,651402747755000086683637982330702808838930125148574963391864364023044112332790908448438714295163755390290823892548016,646477496980450776782103102318184857113295157739766782558370827347513397111353757122011931013303140935189995393759665,656327998529549396585172862343220760564565092557383144225357900698574827554228059774865497577024369845391652391336370,636626995431352156979033342293148953662025222922150420891383753996451966668479454469158364449581912024988338396182963,314022468434757268685624731268654069396974253613450545923184222810381397399777700562198123302007378859480929297086900,38332820853852205650100675203693123705685333733491373956777251151039697429372801919797917606558080265721208748469,2572472061417531545072637798552814136500013085601386872202724751552659261369189511379883874151338840729607730925496547766,2972474547775226998239733994921530070284564201617035212412572369445351418439744078129099837128513338318663603102781631810570519951799,314022468434757268685624731268654069396974253944761335453919241414350692753855552333081137101911778478616768428489144,29089811796104050748218752259242848427128396784602702661218295176610968671529934867626788104459087756753351894563652987107769,38332820853852205650100675203693123705685333693048162344138699073532885424773563167175854064227235234757445007802,314022468434757268685624731268654069396974253613450545923184222810381397310547493190469882559682064478063628986202555,80118163883001635325338484172756440498604137275071184597822009362618997504178229952986510934695357647143340980668,5366552050367791670147392654050027705410816824977064445995119245703527148988860490204371270846875232435773053020997269949,314022468434757268685624731268654069396974253613450545923184222810381397444346519863620627116651746756843311720413630,7692765909952426089125292830904924485194264576860939337172318767429890454561332689626071256114470638304005643895343577601780059240968346649508297151,38332820853852205650100675203693123705685333733491373956777251149212731049054632528611042184224691204173076740544,38332820853852205650100675203693123705685333733491373956777251149212731049054632609760490057902036153564108274113,314022468434757268685624731268654069396974253944761335453919241414350692753855554326923130779285587834327358849006018,651402747755000086683637982330702808838930125148574963391864364023044112332790908448438714295163755516400410894121412,4679299420636255572522055078575820764854166710577168254899741712283239475353680946977389689260654244720130501,571203542558136666567633676583962495709737147287251984240691126987700131268759871550533564875394542320070,314022468434757268685624731268654069396974253613450545923184100204747432560394177523794080044708457222744727395350983,29089811796104050748218752259242848427128396784602702992529084707346109896099703648719947428479448973103395654674205280156104,29089811796104050748218752259242848427128396784602702661218295176611091277163899617774661911963535741386373193165174634297801,6369132329543524410407972740164231543835645436366243271904458456345687313390159774253954599667338224721210434575554435214263981727039090840549046730,5407230928428751673041387485763621167247003390152074294726543025200168569879413102229501811514340536474496694708498184651,2972474547775226998239733994921530070284564201617035212412572369445354709047124209477167329000053381393484760360320292034427511486924,5376638963954068656825736088315664470544917249990879375273234702432159628196260133174882386028874050393769427884136577485,172635677713468771673989520144340200703656814159843829818037995336522876417819106195571429514490892278068456377940627509550889422,1414231471828736177553322149022434924164356621597440653869368030859802571094873148023754023042689976851270734558433319905537445444047,314022468434757268685624731268654069396974253613450545923184100204743047430979642848220251876108699827819090884540880,114631144850737245218832684023751683312569030774547745841329079384696787698860411940857829520612854336948015645768760872501009596761904363985,172635677713468771673989520144340200703656814159843829818038035781381199209565392709419079246215313680440905988027747563175262674,314022468434757268685624731268654069396974253613450545923184100204748163578832677053278553717719840881856594055379411,4679299420636255572522055078575820764854166710577168254899741712283239475354248874260586119516296941190363604,3551002416516607757350921906645855520889696873120447142642710535564710678849267040574009142224433147008394948301474085333,314022468434757268685624731268654069396974253944761335453919241444282978107690439209471482586515652694190061518961110,1408546380778082578136881401167935165116073299305068402118475528331989724929693878722018997257136243923978982171108125744419598941263600378034647,314022468434757268685624731268654069396974253613450545923184222810381397444351968369580997678887812870462345610115544,314022468434757268685624731268654069396974253613450545923184149250595435881681321321824963663715712273458512493918681,314022468434757268685624731268654069396974253613450545923184222810381397399745032125421020595485089427655050142005722,314022468434757268685624731268654069396974253613450545923184222810381396953697456393825729893568852398264500235647451,79967857157704109998753557414561922928852093591941052126096742741537196300625644083786869265377786682760946104796,1621940833998862813447401741539827866601725974928577075327385222566223954523646139542160059821852064217176614711306376001861535738645893970246109,646477496980450776782103102318184857113295157739766782558370827347513397111353757122011931013303141061299582395333086,2572472061417531545072637798552814136500013085601386872202725153262644406768005085996394602862654507669753957659577530847,38332820853852205650100675203693123705685333693048162344138699073532885413883198197710038317526343989880581896672,94907467507474487431305748846934318274596122166282107588590441069538082430953561178011174019488674627638500146414923989714568818867988183521,38332820853852205650100675203693123705685333733491373956777251149212731049054633096538327799097044016073187375586,571203542558136666567633676583962495709737147287251984240691126987700131268759873968975752120988776643043,314022468434757268685624731268654069396974253944761335453919241414350692753855550339157944457853794489087966308317668,314022468434757268685624731268654069396974253613450545923184222810381397444351964381491362132067160750562219743361509,6110451516540108643597794498761343572777758868291588165621177359253750242030180893145892979926904197588564454,38332820853852205650100675203693123705685333693048162344138699073532885348535025394531295610772677569250892823016,329669314667792014031366332639757220330,192409475348488823501843725301242597361065218806917111752662575028711786104840196940403331808857201396255221317470593039839275449835994593772,5376818736208603321726884985406325944829138875145971624248192860245239468910807801477340593037324788484809653441142045170,29171667094931136960298335604744574946564856745228956408333740788650243977005108189370782512771847536028205985761735731165683,2572472061417531545072637798552814136500013085601386872202725153262644407864354337780110709951879735631547739960856656372,21073691127132418417235048845744653406208896450949999809435215192788489853908565887078417173387372641551463560269071187556854,29089811796104050748218752259242848427128396784602702661218295176611091277163899617774661911963634788679364677673403602287096,314022468434757268685624731268654069396974253613450545923184222810381396775247929358018973376548967554838082357410299,2223853730362606986153562165272332018889129729400641072760146067532708578000399948288764003354277279449907528507444194713152497236479]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 218628579125722577594491535823003989914055359410511126657656767910921323055105812739645999153029998644901523926904271516433482818564638472690523751864449404331146032880587922130907207689872346165822200071362036838197802838207389747807214935528438704971722952353331374063770266196559192150944998586190799491227875976170321336148308546489575636546817196819665972961921135376050093546201204903229012297197488926378222810400017900078537813766132240176775761234534519538845088718850614526619100603025941257624499757207571223199719316595151756184455223090902010962879651865006467521281036174239034452922199991359860198540240741044534493083976986779299486798854171796704386274802711878728005089073333956983306564663335776627229899282858895721950650664067261410522896573151254387600857412977584737866786691975442773107168598531337007437186896393408627962342795919067346879778240473670382748546659929857782507531916699652272786967722015260310710705669756219679282479173575931579402570796003121840588171962572676259878620174761238455747958318723680788118641786434314181280439505083936217353319353982964457745899311434235926176178433683759531605527624734217615052656153404002017865508622668971844197389733578317807255896793800012873040416862326415315912620327977756951974612357795806314174858401559732940703848422887502162182423000972315976087686754396503687871501922857261781234804037803010880526273745725413872993001244434883496274069009895738030608008996527604099729704283489730797731914537898781216834462758735153048795098765479677677380489346228072019201077597665841839617871872848374773291199022232030769528471672028267933345926836003231014059722821356928327169393878562579311607295439342206096088413616145711275202690465148438004552262674661817514356687858745301856638204009584248975947920309050827062007261920428303704432586391860052221000869619582757153614534398276348482459490997507191280716349397885838934611486983551552328992019776784211375948853364348353515231964023130426001585720104242378789721722375359710257709469884431663565183952379846018239311307499701989466480442333213170455449679470427163312959799787241747961354259272155226641717975565879902397190941070160351212779585320528390927460685885708855736148027322063837478815083689684202041709882133914314495381196063915136373549510491381647336527603990841859247129560287158756794488856178333195598355238379639704187721417215347811512735470383546222103866006191142973014320825196498928332423416313228491593732590324815819343596839290738579771950015076037131098115579445332332824308190070259468178386896033231803567197881765252277850432175123311978241650877438308519834794492070491958351803996555297293535108073394835372166140027747226164621178810619426526451934969895588216484037959845692958865591191046402114156241246669484434383057141039383521414887210845595211281825402483130140740413630667253681194366065509128342250221762067511803048602241661246289266750045644037301055910780601380581659629243315441582062188370291634249520323238781175514341506389802132913079539347391184167181983948734725215050148153852099320312489084950409187310773267750504087960724595418996787551643174734177993232216354323458022661301818816206682215110931147103083007718985211063940675804410464382555192753708345)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [314022468434757268685624731268654069396974253613450545923184222810381397444390080659290140679253647278398233789971148,38332820853852205650100675203693123705685333693048162344138699073532885370324395315405813658636135854729674734290,38332820853852205650100675203693123705685333693048162344138699073532885430218081037910869479641228953665467955942,2750779433888389536314250076035934063732162712441796217369028128358595856015117297927834324019407556307754920485379427333135023586176,4679299420636255572522055746434972233326305097129188129022132003119732023866094476242944518628466202404567946,109644454175810628323466793683255894013808521962152914657211686490181629160379121135711417687219485598,610769428864968279995975222239864002395680307568516034153003364863202073068577047784475290168227889981870511642229664,54842253607519856987515015517983124007439532344533319747222440,1414231471828736177553322149022434924164356621597440653869368251675240810472028759195680680931510016014658143302055115666294996843437,330047522103732358644612015,52912976876909779832212243484939282420335013944524518700248428712327268326360377945060787113375769727147033345023]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1069289105193345680547396129163369775486326124607745032516280485807094467630117245989742769605189704277393399950640580958348005211548209068589056899132981998073512139520800100360875132509733374720619813110509523215185568029919705370770856236927066078418182719703853329263430337768959797227650583981208091294047728724897420694942575530622697341675211763436572706022293932963149309371769872743145391059624743309952260745948437489424836913562180301969688113519287777096654911375262412683844518790990415040311103956295404526358404636273751343225716868641396531910864628467838264871066614782157629971883795090028509914913350883370554549445612282282836774264031570359244755646707655301106946604584785794035774405722428239181428725927408915852897027180705008488143959304626537556424485190078264459391247401652419274277616480506795363559323323884385181550175260374253324132054149432157018216395112121312039112034527967838392138591097368394439090903946898919360414992584355133036071551386754676347925772758667509023913174404656840581129656754253211500008723868588308581676402719505713615612633342240090849095068687622571921601607862704922427246944038213201608696493633671920838775940051571386536110801273307706586733326311989765785047020027294729626050325672176847526281583239252978433787950688419329364670871980856045749690170506199063928187967120283967560620824766156962796366466648195448671858482808364188180779274703244015089637385826362315031805818150655126370741150287033994368038291590329671374093246841850508339755286812066715404308807273088709194234277963527441162250478780468625646314631028103256537204636452309784016219750636231206307675083267271753136640082679431379576899448529907052452063418539342696399903364101425871684057738674494274889323668108604783640354973110898363332335875545885664716941287700937787162134917944522907691305426983170577252419574155019950321132508738708101433389222316317976758826215485043277809303388149143017618675712197756003191075721790161100607173765004441138323128145624811182478916263133752674677588388335901135522598844847015760484123701738564178607525525124232042580115088721068705861356406381825300057997177527212262291052784317969631277573121997399410912620159196361115170233115405126854504103830358187111102904110327397216886429195224583237566168604867981925507793398186102647039970131448920397878676703184748224758037947550059929797280749476043428407420937326906492244885009644878284858695929941454830610415386425272762185084292901927917167484951428902360685728847667559958696580341967156236431386293800290671182056903888815290444276996583254094571336753168711644462134849329346944021912584967640793390932040025347944964361373888242578656994340275005504327149140946098771889205374210073180797294240698004133658877563536176145021558635176189137151957003613363090701443781151049122904)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28559851261621995014984613944147130,40891863459698679828946869039152325,38332820853852205650100688134643779380374998460674499066609385624803361091777047695356264977603979647356994960735,2867113099398636033575754255924092889553979599218320521124714779638369527654962154319851218894658527439938271192215206364686147763553,1310985411994730774775534437247943028548220610439690053185005317245332002818823778246415262969020264657298419889736709517582626263734229370256742,314022468434757268685624731268654069396974253613450545923184222810381396775198928032000373643451102975034798618295655,15992293159815925526620655514543890907699392432995861028242527398453655186725096851096153021251044478281140894055988079261115543231511970,4679299420636255572522056535644202461035365478711622549831383255364766455911811468044103474814470325281078703,13993059674162261379252036623993125404366336764471160381021616135385424986164781277681512462185287626237773700671060448800733236685815224,2572472061417531545072637798552814136500109430047607398612697166965833067078026101119725144226880034911127107684551212473,2572472061417531545072638666334224571946065353273039397193992182778733198136936569368809985631376971171867016519166836154,2572472061417531545072638666334224571946102408552061467033157103593745754895593896200737971848680764752089703664687627707,2572472061417531545072637798552814136500109430047607398612697166965833067078026101119725144226873988953791403637552037308,314022468434757268685624731268654069396986014410108325025964009639383919321048108046598019729676669175923037268196797,2572472061417531545072637798552814136500109430047607398612697166965833067078293808068081645219004938078353150849310637502,2572472061417531545072637798552814136500109430047607398612697166965833067078293808068081645219004937340321245120203701695,2572472061417531545072637798565045304601412080433621016344757247387828512830827372967439120561881326254562625751875698112,4679299420636255572522055078575820764854341960103933886080444002738355386067087007394645823247169845402385857,2572472061417531545072638666334224571946065353273370681010409401801342002267493054729219511695722557669970118631751794114,38332820853852205650100675203693160760965570591570705429193508819790431566977303942320038760123626181755844804035,2572472061417531571950396325612739356434108872678620142675361334241617289341383423284647219217799368304135064031110217156,2572472061417531545072638666334224571946065353273370681010409401801342002267493054729219511695722557669970118630141181381,38332820853852205650100675203693123705686769337171426394770997270432607333550612506066781292528903019362754084294,38332820853852205650100675203693123705686769337171426394770997270432607338995130376781984830282796530261626568135,314022468434757268685624731268654069396986014410108325025964009654350427596398679719462504064458995256817495310450120,314022468434757268685624731268654069396986014410108325025964009639383919321048108046760318631467472048010676307869129,314022468434757268685624731268654069396986014410108325025964009639383919276446617649699072348396773534635078518422986,19535204946916263919704177053582357508967357759921736209025355358013496928084797046073279140508765586188921910410853229718695434824826315,204451309927573931147099140227364156626392426898995314987017847908768603722195298811621960341639108486162041223733019902507859404,314022468434757268685624833124930009565264399578027962873169728806793850133819045261238508186625714385215061728804301,610769428864968279995975222239863334536544218506616038093755730589248473798453469455431028237565317526769660911009230,314022468434757268685624731268654069396986014410108325025964009639383919187243636855657709420668507125722025652501967,314022468434757268685624731268654069396986014410108325025964009639383919276468407684883031393495799197533179014659536,38332820853852205650100675203693123705686769337171426394770997272259573681200346093944305326802480610704416161233,4679299420636255572522055078575820764854341960103933886080444002738355386067087007394645823157093454808464850,171940924583997257324976727377805845756918888963533465346005305087752544317608181783939029450762168011691959669104629051781035131137664597459,314022468434757268685624837199002022942634930819462817039277765471135880613538056336364972957160446561244686028226004,2572472061417531545072638666334224571946102408552061440064982913656499930017803963268320545686622662883349323244334333397,2572472061417531545072638666436079354823758316367690238194093673533316629320802471416296180583496926826673437378712026582,172635677713468771673989520144340200703656814159843829818037995336520867892440230909767573570600408182429689974868660930889235927,2572472061417531545072637798552814136500109430047607398612697166965833067078026101117730977625511274922251266816873709016,41864131492555671164355100261105116,4716004358018145164538415394595539505460969473867524030266522617555803077580687437678212638661610778537344478,11630833820201538984981510452371612743292126542727987235183433467462791966807489165176520386556306297641982329822648895280283770322796000,38332820853852205650100687139997358451941176020732528499807660689945310524053511563344507434676039501335350066670,172635677713468772425578284677053444412551566239195696178805659757514766658868813157621781501920905442173091084277787340931448319]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 444524216306216618427215886988760185116633947159241637534306096597242311653314893273975690483411570595200390675735200716516900682676310111213822152530708412837225907570974945112660814197583218405217673483257466294987250385200255949594888620815795675813986779791950619893501083692683178993327413839417847848242329684955644547482082586487074935697917869864626895354839482511240434299942700974778771063995610356109609938970801481353507856104022292132137091181169865364756631439636619323534419649308211213408330499232632484266258629870479983127773809929392961930534467545233533016733466867960804747594300382128396635596821209838734695030524483691200563425624241244208754211240232802981052512497223426079411502681958773295609575152143675287700350722060551885689556121632892968221933679653547566789304488434860612804161270554118588476710624625401804331505707099481366998039792630709714205035863354878043680697833880057909440133166682730741401078561584446448479225488798074968848563692204650556202414910769260104600606153955495120472696521718293065745199747552465095968793590255766257513248651772442918208927778499479188254493457358007534917279859911676598630021742412626043999961277112548186911192665064994814702868696691846208621544049641560868848583797093312166452059460506994124609890576423407368723456130740295643257796391310231575190873637399724231151384818605116115336737193429995366979423162461094466118627593999273102115794768715616452250945882573731067589442648041193853687927947016637183393274904856520409074483597392450559408479540704434302038630990080808640296820846111613491675946768147167302628764425071311212490185449471624962680026686101743081096370648952183613385252308109621543649865826241975205989889605848093130273447775345506327557225320050712801460624703273268417457743912678236824431531540719233551319721014821233589551339766433306899003133970687026348847954855153316244122137211272513382864403231398748484854472701556291746368529809626778513771584559037141469780094455597566313907957821412919423996666140202573358986973053369907498998982111176721742811010859149105229075864439085464909268051734418900923655354830381771572492623937974262988407380551869850461347291341390958121463608717494773761119493972883767724931109935686351856589247219976148418519974994210270487300732010375099761615134938234221393216853442623840304863440617540143601942103533734625998288546191254927893979278868533925083611297883391983048769773878830640110746790997060096864438388267264792203943917287319430712488135844633463703018173230407019552312999092971183842092062116220946136559658528421182294576518678875845742791922751791041713555348453701028937646828212545558213499519230494419184692487825820337564881892721157087656071381105997388482327460280625059345365454652029448222684371984082404474211356055598221721549028145154483291170179184002058608935768275156437654749202102574613753505763457616036300719751342302420541007718243423095450822439725017288790907667890392008808)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [571203542558136666567633854448755183231856137538039862039963776289644342762672286254493467192366981037609,1113222863857309871439172181589220615322639134633910337175188335875343995770866494224142680723314054381106,670513571998710104034163853632656226759287317595274805,2572472061417531545072637798552814136500013085601386872202724148877299947366273475664611192517968347218205305998686666294,38332820853852205650100675203693123705685333693048162344138684107024922311869223273105292201870097763898509868600,4679299420636255572522055078575825288203804995625117838399034093770512306577715865346074480358415579603910202,314022468434757268685624731268654069396974253613450545923184222810381396775198928032406051550921520380861806303886907,314022468434757268685624882029212404657234085191369553924796686682049429606847481038657083916030206234747943545585298,16588313339014498463856755638302335258622969744857453063498804101666579577623349599088255132876511,3288119874385482498208415924022,38332820853852205650100680674795233239003341317087966745877917934780067967016886147327768595077712177615570321258,4679299420636255572522055078575820764854166710577168254899743173874210460796612416181035499159268584100839310,9119521700719082466831191513397681639102852134080975650780330735234030768195019666772397106572340563307249587,38332820853852205650100675203693123705685885913639037202606205621682235857959145963288909545388960369419338497973,74707121772290723568305566803989432209273308372998802210792626257132734575913608017720659591894339179483320401866,612000741558605607471559203258282642826424583272275535412171436827003093425338757026696491394367517910708753088495574,22578842104904117773873312432522866038034627311841913183914773794459296027318597023336122967789734496646711839341072825738738139530379263]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1648455195966651924847430696668721314496772212486703509299795871098731534130909922231430380847546220641763274137445196542420093596258048195934084821182370785519751900394505982387947876537717150221143819190965300154448720884346308944450227512975449157408423434535381684295187340627506234806656740959573060803444084627290591461703558111849363856223426916713704697155103492500066543900343518513241845052558038580832879941591194807497473487895959661291854942595750577587064644059465050400789998621537672848715478863776648282219408259297114507470641324602255818857300356757349688658199252916076496582437797572069535681019663607047288363765132704402566670148474823794710268448007458133164231692680880365602575864836805565885400083825676090758477833081763698576085357799971876241212781757192793639580253900261441000204078872899815382622035289468349684165461966449471757305737166481574615805356117970048856539082407791106793378871463821449492500796971075886109380479066014681138044727533850241610201832422399295312502216090176129733135928581313542943462768073514480893631623768862152841416800221393660611874176422458527692344141216138707388627500357727366616246951385872405541485535900071375251292535167568289653914531442942914133702833567316727623816525785019235928521707074901740315006004477266930132277230806549872549872466689785026895771952151179557746264209499140163411092865665170550821043187860642189632578787374259820461012616241390428375608271808702763006997664102713180178415870133061648070886587391863168013924910730846316843409870421625049338681230943162267132660916342325755492985926593525669272551022516077854116424879250170624513518505451586274258729648589912463610551848196562122308524767928923833556541836340430505530058824179697082494887314501132904225808720466003207964059901745152389876303051625504736166908343988527785178746172564638361976963288840757728467517194748570729298535594035808440845508597312498855717797864600498526177159805777867593362550907809619589776044582473716596832000739388216009016532266842588087227818675312153374507066751351840739524693401038281644744252603566788023090305617625050873636782809906378268486594338227353376518600248244511571508325319355547102411574725680665227548249571882177360028691471869096795087692269522260362141052372066512093579612843757726736940828763794395648854125039003426820691812264119223842825324257831133146841347110994019655833875387210250562915104316652478135193701915455891501211230771498528020255300074897513836918151266769018324657793345048186473508010590286574376858008501102490157938849415767586190798818039775133227972887977589781272699824925793173147893069338000405945816099357839011948628665659721991630255104721877442056396086126929906022510269701895270544853624376283067586598088140264089984389306008253094066359653666602332331152530168985346140298176968645937060988944290393742102678846377448098552)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [314022468434757268685624731268654069396974253613450545923184222810381397444379191623548670648422819290960416670335071,16855311718504612224156133351627447520375851381821503430761275871040526635627669473462907012497516,4679299420636255592893909361634820047017601257247338830717121408879426107993035411761697336299287947597955182,233962301257902770176578692055728701551,38332820853852205650100675204178931750017443128651904375763262264520427952992035419426490682813854058157229326449,15577653234929713199536579652272246,38332820853852205650100680675159550366110439466859108232747476281244295437509582580543275878808252279774257463417,37971137020589300609477045115306106,171940924583997257324976734766132964486357179678380971457995035986700830676147637943351266601273239927629104929759328855782952515033184190587,38483200975587119861358590925672579772499147128609236428538876629750427752100914657691275374509596135334541901948,315254382392009685904249593161884382598030382508547933613020082261662772001784703421634432723111868722884538292879485,38483200975587119861313772152875088514958943125970516463354242507204781574192421696023052337261376941516270977150,38483200975587119861350440294968808565260348048078435125787384146141919583590826896715841137270456412072287780992,38483200975587119861358588438873961234119023120499610735867047570384761804958632435916472870114608806066347163778,38483200975587119861334144007158132676570200482571160100498972398992592093585737773121006086872349718422820601987,38483200975587119861321921791300125760052921334908162399002905279989707036807521688562411774427830771800487346308,38483200975587119861313772154392850464582137101702480554081336159035593646276446566635662559835846511587236102277,38332820853852205816986905489662528186630672222500149152690645523642965213403490733728880713627224078591404916870,38332820853852206017272358248673731563789592935266215409177473400801708430654507421927865748767064989064753168519,38332820853852205650100687637320557808259814401614740557182823439786340246704978509901286849125094266927061254280,4679299420636255609192186647507538323317615180293917869125311683390665134006976051068638990877991568370942089,38483200975587119861346366223016147003781853871405582045478563456739800881094173974950762875310367318714985070730,4679299420636255592893909361449544560618890924785436266174672077057902473254012814975904981398335116923748493,4679299420636255572522056596434131117531473989342646866416920021255361489936971085403387788511902326207922318,571203542558136666567633861876637776760373520678651759123702176522977993418644468628038421098624129810576,4679299420636255617340827876081892454702161651746961669815238764755562184028630533221188632490625349296701585,4679299420636255592893909361634820047017601257244526542014108845582279192160231581282576933700298667592892562,4679299420636255609192683970743948109849342620993415669366456045745030074485198771490805965492403714165686419,38483200975587119861321921791300133170746632523144669507545945836015809646086540289558510299713207278240784302228,38332820853852205650100687637988416944348876301610799804817097393385610370283307554163217511697549367777792475285,4697656369090224592446523656164543516403494900190709700737476615326185807673940499477847717444218432310591639,546332624233171130998039108121813316994567029493181209787223883928,291097320541195612463205354795485425889944297311296069537401839631138472312937647795513119535332118795703025303742760202579067043,172635677713468771673989520144340267461410772069088105708174781843469799556724519968894520166646151834534940781955951124969275556,94907467507474487431305748846934318274596122166282107588711954224272644045689976568815475097512504868897365391038940920897586084482564342062,44136563633107189239203163097121071,341189497632245490297385709336867282196081044181397810369978215080293636608977369871665110483537943773116569339842649963643388209,52380618858667813444621443121981750652232251507426826179888871379552917275449295008872945482426503562657499038223939336989619596101726391011256003838355,38483200975587119861350440294968764101098080918659392474529140809985303927916715290739249985558197373430506045890,571203542558136666567633676590296863319846901379513592054576565106740552422538828769059944205258187719154,52175932043620552106388736885126938900252421087270650343229899101087424753637411636993484735000254149198145431984591299444126766283318127709594807550455,571203542558136666567633676583962495709737147287251984240691216201585912517708994831562942142299123073529,15577732467927930598208705726169598,38332820853852205650100675203693123705685333693048162344138699073532885370324396532449429918648541552522521854463]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1701178693179899055421590288148673176883295020531457044805774665371007970445206474530802798050447978682478836447852213184500824168196688621785467200179192466923687203797482932978940973916209726431378735643917239786847913612609457743941010742801242074354316424412280848341247866118643552959795444294035490582289290705817400965813052528550346987097274118052786563274124290794873078884121782550386871292548015385591324831460397351093950184385397267244158155965440495478872729856133516954289867124044949870876018298145792818831033817671762538055437768794760987027246675965443193115430402928619608061521401997109535452285124843449405098975785216486871863440125424278660537993503097092655361368586085636737660394281574782971601608538470025173203873148123561587187992797654722317819848432181625435497717897974373780718821455909125515129007328195964290961523053135586171098902892176790164190085380471559557718845306169786285580190627936299770813083900683294211583463599239487569037755439138704544456989481945951774780960793765993668451996708513072514838425430161134553928275851964046874953757811195113886035674835857672715450239554096194791848604353870090097089014083642700141547980490569006009888362939456769785721674042051318369498768596631398809409353082431540940038697927889553349395756909227505273698679242284415227494821418255952283974816388013704767242252142402318785282059429369295714358716670624214856837029490242781366575899212547289867562135296100743410127138576153369848650119360220132648976424659825284544231165533124305122113655168294324572575100217725661448210206050044873521171102244341494237071353909080342890407835894180378110918701804859599718879240749251409095248209720835516908262805423036444807232679781366435889088365011188638454370249687306892193285719064969768066360730048265683165526481888309130489683865299337978121913308022375527690992151835092941217982093832298653989366082831700764973806534358837061136011916112911125108950483103391920226155181245023442052019712434389313362977476666027967844526302337816751864530957147383111810158510602405285666139592060400881940114415765593855627100221543044772933790182457331857977443778020925087677690840300871562771696718238611636739497159787446764699073028552764014833123484005504889974264974377634817240939790858742168227150103215150322646828908499336336470169247973834187711717551197800437595858712303354172390887702931648216911915038934865509482628211477162606465748808518733967846818042353497102429011011679185310880831222561904031316958643769126475234587488292016580131034638468375446171571303385156288037009453083021370823726043491521977131431861304111072116144746497598398459227341999174792756842939798736989101966310221439206850198334400198016240041568766214240595999568772219515132454652674000848496122889941355090032579867240763795905360840843168451028063480947338099192560125082476952478293769843361101305906156414839616414640868011941327727872702259241673119504896347234971011167098007215998353196148369436894816383385979328552458243464432577841325826008350504)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2972474547775226998239733994921530070284564201617035212412572369445348127430629435717015527190148223617653637631050364650843822735880,122303093754044639648848237565043294730,1841225312573934535531741007791151919282497874863702049743016479523445072264155478914827229000025920089540967206719121693051233354291,173312929573678061142068121560522840003275035292962395142806737912915819874262137714622413489585481407986520944597195877173543508,1131140821794732305123631764305168877885006895198436715298434023394331811916728193204498323105729487159938,571203542558136669054250103193027169073132571568846065357221329269653990891370725652011387355802911228598,172635677713468771673989587339143990929390738678803889096068984999676884799704474586928899168702639007225405293377779768863343308,148890899172158333981001919717132223250,173312929573678061142068121566264706907882855867966931343629128567399037495357164673078883116466151016600037161322929365748663117,571203542558136666567633676583962495709760185556307063159221354522204454739075619042358579652838585123791,314022468434757268685624857578811292029699032028924456856111752343727536696636795034078441115877746447605210198164446,11585384217221006766516820155954467368723033117917268843597631168865665214251464476230997726290259096493755190967954311330513148304278527]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 22613452067089811695025057945950086499993514723724993767750070725190611096676297272944184915465214911881039012828578746869986473713116986242323680450455607926943344297010470277946697766668668654155557065280260840209666436394375489319409851565970156871226001235821200718596916003895133717228433859595937705496489232610784987862866475295883694405567414656850937591258470125778919464790065121432559885457272440103810492795239518923834619926578552003797117231436522333617908812781236336720842771085937697543124753540977867077795593185182391347936893530091434354971810100474324110738315677370329634439401018150535640266898427784641634429085123653792135705989508620891746971200540779198279120203139230720831745861837900199333698892537833376528274170712913037623466041235889291807037906236087095139147441424555702045598381529006905050556209886779430439608154986785321316424338548003502866550349991418134963777385879167393114864378823232865442256534023593422853233527572138032292916148593515743182534620341660549435217723231067504023718644962137845715537900757335446103914910419419853129752357130366912658490805138033928941528408540435956098613377462922081628220619547702983346281876463183936372396395868380920967689382797747296617463318619162316755573590005945678686382657500166763693807497963545708871769117251999929310280463178480744132759662637117808146846766649382567472845222543002596927323316364445980695879677683647315712292109383519762103093366629150445947407902126915319106045296191849241446806205886717525870779734467528348324211447924181470607104220550916136914540609284046216003970318219117690276943830864903487906244795121883915711773027121814418897983017625770090864259944481474166983705049918213147088037602223723444310551149877982090998696162651551288384937529229724429812347526498133716122066552738448025639301948909877545278321395101851672693268935342689662789720068913376552189475882241812350819196551140331540346706533965029345206202491286183482274636824826044415495934319031900945242884010088907278434876638029905341657228854565041989615610847138031913941976856938334466623784292289728248416565427639073309559379769766221531799635750751009795904905622905607501934614429949016034722782802871571137801349741358864280180883787101270543573442065241525384596619088190357145688690755688896891203023213214673402362145468215299345735503792323070544091486653083307224881014843898252868633394990994196144991976453659568310113208129100404259349524079460171377188411093301537857074760050708386629992351918739094337447394501122738144154469184644619651068408883435253939667962421868611665430900356543665406121062003862504747627513247759326129056689137889349144928074308495797289842473662586580351303348304792028121096506549859045053347857433370585171176369242738483718778743056235068955377553151173364218616976119759991167410955942)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [69726994941178792305619345286128234339567522862213376982506241087365738581229709087344225924744856796,77713256278241230099979656041644159382571438344989065050217743407770015462460870906879683160349354495238639568096,291097320541195612463205368234774665451974886820259450343385034876367039661448068360987599117014719015803445340209074589925491937,285804709538512620672153285104282060003,38332820853852205650100675203693123705685333733491373956777251149212731049054632934279041297886665767516488451300,38332820853852205650100675203693123705685333693048162344138684107024297782098019093905849141887377910058289579237,5084118469952036043155143626610695472401204247563710602732364432572770476162985781764636157510761584988210776139400070375,571203542558136667562462585869461652129802374069959322894672261767757444723612550449720674681026246722792,38332820853852205650100675203693123705685333693048162344138699073532885348535025394580813212344092780250079020265,4679299420636255572522055746479437300219131682704616133913788540109667801649455653151002789149879906007631082,25453227270485988591193811997060266374985688825238249375655170544318470260161204282888406252890882066289210101838468498965740,3107083407041746654198463378547395797727745217924590988239156560585750764179834507188526072688659502822263132993062290669,379282642461150714623835861639086401089812648672435423369037666084134623477292515313981209016441006364569786195756270,3107083407041746654198463378547395797727745217924590988239156560585750764179834507187861539919445499076633713688686216431,224758949288810368106901978490130849521789291365198004119020566348076791047870541859675508345450562088596632870303901066626974961,1719263723192705034157155853876591813832734869495862628344582707138162622243301805664227487864167193800843321605153077594159541503219,939058338617239512832677347522573789696565500105095133932167818289781549629068931839120026372179673474603522287069268537024709681058607983084790,208512837799821218539059707879917702143882762856351738885367157092473283203911502326749450894970358393216391355415339757081838839,4679299420636255572522055746434964994885097121572440670059969435351525108265773241226495567446221899725653424,38332820853852205650100680177472004250765918715940619028559898234914511140189588453849500128408114669544804566449,95279790655091007364847486964044554538890792294602043159474184849002998489574625135260853847572681775225802972284383997600514842954221864427,131005367631668677249127850769355753411440972455105100458429991119130112089738571960666632464646995321868390404693328715350628920365143934463]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 64774664564013845176134549814994445036785506370537229811897158909860895981158512062358362736537276846355863825607322407003345497393918374905304384702569938646504786403883613390263587834528748859064704088272517005278889848490531040450790730146818435723536821609233345803628118593009002159576033418750804815430593785979413673936690828973538568415470343844471203346365328054011780828612561025155936370999120039121728070345788428654541546511702112494976413903813306951963275918141034275476797318109728801542317985811379347430364608384243219831420606245220789857768524419096425681759880147183228043910322512759419079238991266430739567172581363607725287078188585428983867873108246283048866566889889942319117723721599083294068941217679737462162957742180750034251681957452537863192900722188807760317644709591789675890508084890089894750935185442050122894323439355460332613952264698298835085905448649916834665748634014166727305307840367016637009084593703024113348425887254849629393001150237931454138401089391634342184112796197057219758023009343720767527769590107521953399691255977529715855929880314296881266316967381972321680095666829513869457211406277965522919597370874582197915975752748782671935304756539873150421482258212371871538308557705335187811232320158075007503960262927973919649111885787344297603974411051450896935844074645197611421608736280699596290654456813872307529077526497680061873411776213650610204645707950466011625317833903697360296470720662040275790714038714502265677948465103669348890750640035112960359339459167155183677015477782076474400568778813202173362394561942916373861117742912080392466569013845861973260794509492783829641499556183469269786933971952863051998107883947890059385133788820439380409423573550966798956085223380653401493977598849490065616268482770405533121080037308300441679936936470703487106037701898268295428943648314117193338274021939692080861147899280511046294387167525728124640937779332701395073691450299041976538998023400537347809738443430078883155383443710487040255710816332867618479918800728473677264599019333452884444405098676981785330845346679910519004724017457254531333357801140199040606330722911095348771538583060591759765912171970173279603333532269342123661418043384873134651827703914119868739206310202734290486482964765386336912159807768813332718364668781305159637636927649454856241845913111539070036480934126756275382254371339253215641680909722783200071295746532244504227685375098751490368170607946715406063072940787301434119552139728715979190764468667326281762122346283495469640853100575967126216358154323972693202383802497572068689941011558020763511616740020845241016182547204476260301723953034200012790526414078025495437555310333497546017459087647230817058748214079024574727736051273465600415850420589670313280982572802961768354196463930251089503103613865951181839790986453672572865478241589746114060996396602407665272799055735677895090058850077124)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [69726994941178792305619345286128234339567522862213376982506241087366063278050359948624612553763440634,6394118513020973320876641006101287920513211055355762795380089093378045757634106952750783098408255898398634634277616942242132297672813968906831120379,21073691127132418417235055954609967693382167374015452618837273819556593682577130070722091056153940240586662374019992521918463]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 679659000944926317415872955781158832469317414827778036729844800172820934079588421084517215610716879158838676233408408255593026318367757591445738384983510852679060148471404517543086098876490623171027866625672194697900123125065283799259771288793598795629223333307387255646176874758082987286866974665885048085723557557988075240789199337486877625289590878291593849921794483067807845026796055575287050654841744624338215822308658169453386599094683820556951051150665726438317404570774878977098615295597217108102083248162505981437829655991492148832966234394261609634234900057049873450217881770587968053623953934583323492211324187675039462905202350456866019721910248401283172567766463830308426272631899075796770466523833278378623080192482851166373082204298178704765005382165509015636293315407458690603394082261191627750302624038574472563950281564668248207389398652058531900993656546884995392806568722931636465429707569130444359290670410506049021105413934427340922517360406193967748523855429108004826784881689927257759590808954596065967999792041154158668831989058063439579408947965864537502601827871214679174955790684942219630143948926532443686397930078234003183954100192495930865867398761199621248992051286050063403431411941026973494672931617300748790648693207843307571688067344734482975538247891009905640893792197563371438788451004054664647419557355643897959399591325660120277518700595551865176720715878869513998790966600980155400235626915913997307879768417122374995944131253817068086178768882616106393410080130678153032506166928781119678123759946998508339170544053447750058893229665813808852189717256925949695298470246350387907983108048233394031546907803428978004920927753119041124770713652629071781456198474221072504109627930476402981446142456895857253469850045556809169079718621206548074525816302051444453580001197283730243978446193072981128308061187692818130891842412188871692430047066543375981451152399495783550779554523031837949023021772264303435019441172388454114917197217859254684146632809667477780996266760265607405564046250579042375941330417888864447802037267965684383662048957221443269158592238243393394319218501446925564075521307441989846273695272447937498529461167480233298754643225130613055821411955655325914464076354982057809925718817470657961389727610390069476691909624639066557050065567899461911140659370718625250905162942358961266916323382263369743500874453570141316298892321254525149460859287546572754372239770266567224978507174829252120973113512750852918260179908723664028382592815085889598836058171362247804712064758520331396363244337817065252052916407504079347994893175717395646458603013869500722473293693594692167336892725386986783887175072229303995006781761033641113230500556791320761193570395736770020134342552724002495008476)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [8511596062155614295119548985123075480904238630641281369934843882735075510402984132819688938915902]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 63 s28 18432 (Replay.Compact.unpack 63 18432 514206742092174618717250476654226390203031813236331171728459681295808127443076428141324807635523312067062099285783026330391067551873152716592306460995249276177155319894109731126811682979629330727720495718484269827212918467321890146299973680811044722782091392933550134231814038494628073333057600631559692442856802526152009857609879616864366695281)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62422707041259838368539800808092413428036822323570829308515545092221433020424 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18494
  rw [show get s29 18494 = 62422707041259838368539800808092413428036822323570829308515545092221433020424 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62422707041259838368539800808092413428036822323570829308515545092221433020424)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62422707041259838368539800808092413428036822323570829308515545092221433020424 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62422707041259838368539800808092413428036822323570829308515545092221433020424 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=55 ∨ z.val=73 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b27,b36,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b27 b36 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b120 b124 b125 b127
