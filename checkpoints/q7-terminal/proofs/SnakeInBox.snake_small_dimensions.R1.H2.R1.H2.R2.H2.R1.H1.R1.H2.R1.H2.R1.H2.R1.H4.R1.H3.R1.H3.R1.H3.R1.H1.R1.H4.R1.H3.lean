import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 653673445696395303623195672580)) (.fork (leaf 57729259741193) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4243725)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 79716807745545))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29138736029701))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 47832446984199) (.fork (leaf 48932092846089) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 35737953378329) (leaf 4342041)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 703197093815532109814848192524) (leaf 4374813))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777233) (leaf 53330676293661)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4358437)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 31338833174565) (leaf 31338833174537)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4358445)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374829) (leaf 61026049810471)) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (.fork (leaf 96211495673899) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 64325255864357)) (.fork (leaf 64325255864341) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 31339772715033) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 772530199529254877038446444568) (leaf 772530199529286403885239795736)))) (.fork (.fork (leaf 4358457) (leaf 4374841)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244527) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4211007) (leaf 4358463)))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 44535523123271))) (.fork (.fork (leaf 48934106505287) (leaf 57730333745223)) (.fork (leaf 57730333745161) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 53332287299657)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4342091))) (.fork (.fork (leaf 61029271330887) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 51132995625029))) (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 53332555800661) (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034775))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 53332689936415)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4211039)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332555800609)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 70925010280481)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (leaf 124801482776643)) (.fork (leaf 124801751212099) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 886434585716887172541300916262) (leaf 4211047)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 62129722712109)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 68726792429613) (leaf 69826572574827)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 4391279)) (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 67627683438643) (leaf 68727329415221)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 926053502972490749277473783862)) (.fork (leaf 4211063) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4505991)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 88520417992841) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4522389) (.fork (leaf 87421443301511) (leaf 100615985504407)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 106115288539289) (leaf 136903761797273)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031887) (leaf 88521357598865)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)) (.fork (leaf 4522401) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 101717107876007) (leaf 105015642808487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 105015105872015)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 135802505322647)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714710) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473271))) (.fork (.fork (leaf 4522423) (leaf 4555191)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 106115557187757) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866551) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 141300197744829) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 4407759) (leaf 114912858316945)) (.fork (leaf 1148880900271092483463989821520) (.fork (leaf 4538833) (leaf 4587985)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410953392339) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (.fork (leaf 119311307415701) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 140202699612375) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4555237) (leaf 4588005))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 127008828350631) (.fork (leaf 136904835915945) (leaf 136904835899561)))) (.fork (.fork (leaf 136904835670185) (leaf 1208302022488926717672722595944)) (.fork (leaf 4506089) (.fork (leaf 138004481728715) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 140203773255855))) (.fork (.fork (leaf 4530727) (leaf 134706483716275)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (.fork (leaf 134705544077493) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 136905775554793))) (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 140204578889919) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4489727) (.fork (leaf 4588031) (leaf 141304358969537)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 96216998600721))) (.fork (.fork (leaf 99515533533201) (leaf 100615045177361)) (.fork (leaf 117107719839761) (.fork (leaf 137998441078801) (leaf 99516070404121))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 26 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1138755))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12886106176) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 11275624488) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13691543628) (leaf 13825761358)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 2236427) (leaf 2236555)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2891787) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3022987) (leaf 3121291)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3596427)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 4137099) (leaf 4186251)) (.fork (leaf 19932512272) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 27448705040)))) (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30938365968)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 62 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31072583696) (leaf 33891155984)) (.fork (leaf 34293809168) (leaf 2433171))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 4137107) (.fork (leaf 2236579) (leaf 2433187)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695331)) (.fork (leaf 3023011) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3776675)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 19932708904)))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 23690805288) (.fork (leaf 24764547112) (leaf 25569853480)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (leaf 29327949864))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 30938562600) (.fork (leaf 33891352616) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 37 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 33891401774)) (.fork (leaf 34294054958) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30938660916) (leaf 33891450932)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20335558720)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 62 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23691001920))) (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 33891549248)))) (.fork (.fork (leaf 34294202432) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 62 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3023043))))) (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3596483)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (.fork (leaf 4186307) (leaf 18322391116))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 23691100236)))) (.fork (.fork (leaf 24764842060) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 62 1 (by decide)),⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 33891647564) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 27449213006)))) (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 21 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 24764907604) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 28925657172))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 34294366292) (.fork (leaf 18322473046) (leaf 22080569430)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 62 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 653673445696395303623195672580)) (.fork (leaf 57729259741193) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4243725)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 79716807745545))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29138736029701))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 47832446984199) (.fork (leaf 48932092846089) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 35737953378329) (leaf 4342041)) (.fork (leaf 85216110813211) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 703197093815532109814848192524) (leaf 4374813))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777233) (leaf 53330676293661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4358437)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)))))) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 31338833174565) (leaf 31338833174537)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4358445)))))) (.fork (.fork (.fork (.fork (leaf 4374829) (leaf 61026049810471)) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (.fork (leaf 96211495673899) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 26941189365801) (leaf 35737416622125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 64325255864357)) (.fork (leaf 64325255864341) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 31339772715033) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 772530199529254877038446444568) (leaf 772530199529286403885239795736)))) (.fork (.fork (leaf 4358457) (leaf 4374841)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244527) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4211007) (leaf 4358463)))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47834058006599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 44535523123271))) (.fork (.fork (leaf 48934106505287) (leaf 57730333745223)) (.fork (leaf 57730333745161) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 53332287299657)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4342091))) (.fork (.fork (leaf 61029271330887) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 51132995625029))) (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 53332555800661) (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 4342103) (leaf 53332287348821)) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034775))))) (.fork (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 53332689936415)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4211039)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332555800609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 70925010280481)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (leaf 124801482776643)) (.fork (leaf 124801751212099) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 886434585716887172541300916262) (leaf 4211047)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 62129722712109)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 68726792429613) (leaf 69826572574827)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 4391279)) (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 67627683438643) (leaf 68727329415221)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 921101138131064978430174593076) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 926053502972490749277473783862)) (.fork (leaf 4211063) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757)))))) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4505991)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 88520417992841) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4522389) (.fork (leaf 87421443301511) (leaf 100615985504407)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 106115288539289) (leaf 136903761797273)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031887) (leaf 88521357598865)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)) (.fork (leaf 4522401) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 101717107876007) (leaf 105015642808487)))))) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 105015105872015)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))))) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 135802505322647)))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714710) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473271))) (.fork (.fork (leaf 4522423) (leaf 4555191)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 106115557187757) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866551) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 141300197744829) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 4407759) (leaf 114912858316945)) (.fork (leaf 1148880900271092483463989821520) (.fork (leaf 4538833) (leaf 4587985))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120410953392339) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (.fork (leaf 119311307415701) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 140202699612375) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4555237) (leaf 4588005))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 127008828350631) (.fork (leaf 136904835915945) (leaf 136904835899561)))) (.fork (.fork (leaf 136904835670185) (leaf 1208302022488926717672722595944)) (.fork (leaf 4506089) (.fork (leaf 138004481728715) (leaf 130307900154029)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 140203773255855))) (.fork (.fork (leaf 4530727) (leaf 134706483716275)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (.fork (leaf 134705544077493) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 136905775554793))) (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 140204578889919) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4489727) (.fork (leaf 4588031) (leaf 141304358969537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 96216998600721))) (.fork (.fork (leaf 99515533533201) (leaf 100615045177361)) (.fork (leaf 117107719839761) (.fork (leaf 137998441078801) (leaf 99516070404121))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1138755))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12886106176) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 11275624488) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13691543628) (leaf 13825761358)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 2236427) (leaf 2236555)))))) (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2891787) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3022987) (leaf 3121291)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3596427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 4137099) (leaf 4186251)) (.fork (leaf 19932512272) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 27448705040)))) (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30938365968)))))) (.fork (.fork (.fork (.fork (leaf 31072583696) (leaf 33891155984)) (.fork (leaf 34293809168) (leaf 2433171))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 4137107) (.fork (leaf 2236579) (leaf 2433187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695331)) (.fork (leaf 3023011) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3776675)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 19932708904)))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 23690805288) (.fork (leaf 24764547112) (leaf 25569853480)))))) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (leaf 29327949864))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 30938562600) (.fork (leaf 33891352616) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 33891401774)) (.fork (leaf 34294054958) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30938660916) (leaf 33891450932)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20335558720)))))) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23691001920))) (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 33891549248)))) (.fork (.fork (leaf 34294202432) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3023043))))) (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3596483)))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (.fork (leaf 4186307) (leaf 18322391116))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 23691100236)))) (.fork (.fork (leaf 24764842060) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 33891647564) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 27449213006)))) (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 24764907604) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 28925657172))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 34294366292) (.fork (leaf 18322473046) (leaf 22080569430)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,249068825962782262550728705,43893531317140859200334999466348547,62721974620447916003340,244597423605445758851319034609527066637,1862084285640941804983915515921,244597423575720689470342858365197520914,19959713518988996835090832587165723,334986226650931677965469319433167835168,15659842670925289361162544214577186,43974660955555465882030788471492656,252573765106094788093570493781053444146,2795589178279578608743152335584827031729545696354209435724,43567507215594198805125342282715214,42512821916204311943080085215842383,3763488851832612090560235606107,19180040270022906191279623248289334568771031134,180786690887057399296261375476134842465,4536095224758256227553485590626,32886730854116157514563312765433374896712696565862,4496476306026850073976747790439,244597423605445758850886686846007808106,281815159094122286975633414628268478592,28162482003231653262610982647370906712863131726665294305340426007967338666,36348613619248819020206102291976366,180781498580256658232740009300354928816,43567269502090665129625028923592882,1388517561582637863395403227187128130638014,252573765581478272060221599536183152832,17525824332698954829484502415053011,143572283387420077274761663656783253720,34400878286054996355003299541553371,139864740060,145237709021,110339657951,281815159004971260743622292214492958945,24989711405599679413259709092335843,147387617508,42269670743487100654289191162679527,244597423605445758851427121000583958760,2308629782568823610469485178274284269998313,149531234538,129667010795,139865002220,146311647469,146312696046,281811264772426257750606996552715342064,285803329829589708031888176537700602100,1287211731688800043706501192404475069912759643485245686,28337441763843861025016,85176740397914989917835510178734941568115401516723877990109435,233962301564917945434128989302559871228,212692057929625910616795628322530791695,2206991148294064896001969964121238533673771585601999573264,162180745131974368052331511499049046293,230707052570473703527309193793966795458619089872218075005646046919723120365846,3169281252668872079474821173535,230707052570473701518391361354343359099538843773953245342449069606829107745060,289791906223162394432705172794662064421,196739374274607258476056057037340283174,212692057335377215059369014069516308776,20690524005632652321436197424140600,59462960964755581955645644758873348912029441834539854537691452,3624840776063483376198047174993,24015492156778941693797094019338578,3437802978910113995494295695708959541489844862474809692577371283427763,14929606600550300934881348075033013,169496772565011004988657949508204433856,111667078940856538002387589058337444314,25962128087993308903481781278216669,230707052570473701518489494946486153067603062492373216684066496448150648558072,1889952174657320562839465942601614565929804287937521391075872738885240114636034559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 124315743216056306587403336971050219909695344647989799815444146185498974856509474836186520221099863988485699485941041122805552932675937984814942415876107760772542107023160321177212146905833774700092801023253786988065641168310465342624631849350060960270355140847118439065751158610316883615822978589716021212459588189853344074244644319713439620424464177648541677854377326848520593435339586730808190981278539648035538674749670892354766725994996569710660833453986534614132077677917023361583462497770560705398742648551041376633997013121119192522178542984710238496913026497870965808026557095006452976759515472443543661647042850686149319711089866560388452040525537181814362645740659072923808128380898838869966568798881792955826268023478519860840731904582161533712197767308160861764005967203676303118548693541586215744680566677313108505212652129877012017875371381947613836648946337558437074302426483921208099921994496895392823436999027254337644824027318829112161185919603335166937746309364463595884089247021765171191838775813614434436807895901188926491490328992132124947571447154872762891267638017319502559025177764871140385530774115455475237578309557786360555074841561284032576440932040850348268779781531411429344098878885233749404348524184473836941844362680409356935459179192579869929518822772936990904428732765231180491398829762720422696187047829753395218491159635968238083762723047880608157844591388215272700431439420211272934781073354900073970068446370560693734008744641714831403071960830763523448773397976492608806556080967662934207944690515681992519441075981618765808154807938742823370141897933398033984941942817526831651576414516559719658433657180257021996681031470775233463879838940821067355260876229273502965954794824606540355199402063559062424224782497623758779010229509054238013410923411866104915387548045160699597753019850541609943420281625775321461300426061434497715216594831464303265456097865745301858672284394088961799289002350122070460509352973889965380655958880200789566737688784131998079298336475370804021294304635162785256445663744532998811908942394651126303668539290703884365685468228130909812588010278796733901006723969944994598481970630342574584894526918972366073698148882277232253832776582900358521200712220214863189220529189229903373004695499184234044536041409268819142627294816841699493247782307720063907287091619450985832708349542540005267531821266068719653368646435837533431253217363986969448031739167489674100870193098915691408931921284241462026971714387207999371542602510423321379304911642509004939424891736100023379621448759255518165238742279073368264955559093135059512375103193504688681648217973066206599185432884373651626795979552333394318370578983520133568133408505742724691146837452054027498856189767663651465924664165931434939002081696180402276609121120556041800139010447070276909778647050114921270953216702801651882314097863063904015382501645843971399028312630034082162139800949989100785177937631555960621491002688260051931083626688722313770671567461603658718136779118212720609555681243686382524283563528967650337413515544694786102995727505199315200167994879598987257440910990007429910470329598256707767901486)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3169205088866370713557492830743,34401264525765547754731697400451615,43162096766047774152942870219264575,271180036964453118732863071963556090432,24989711368122979023220606944547412,24990355211791360284353322327609941,2308641084901010426155525582032168899842646,34887626399937359663897861271523928,43242750948432238402841872903017057,285803329997958015855437189731939980036,4199373111202938668743448072965,244597423575720690355786573903255999242,285803329829594543882776625237187826443,297767842154862020708585894520412967693,25962722349988821341376621411570449,265862395022569459364472591800288678675,334986226650931677965451236856615932692,265862475835286759219624245176182510358,2911758290802637286683556647703,2341300877963929563555027474510490168103704,69726928163064919210263381402690993893530371107794227327412660487553330676863017823457718353138193178,271179956122054270383555546618413191963,271179956122054274810828167504234025756,285803329829589708179498160130666992413,37321971159045143031472553543996191,244597423575720689470342842972034732832,8511587909534767719914747483610426647475254861999798029029150940622697322904576270838963186864930,40891863459700451058728490971697956,25962603507745050016945417319125798,289791500822561956476607493682885169959,36348603640774365979220955191317289,34887794776707811614253449079100203,244597423605431251003163465779297948461,904032306555553959086944797447808493758212629883982640,285803329997958016003047179914728379186,42594189297145527381072347183256372,34401314102605517420796239815283511,35374632025900666463176820036080441,334986145461851585601670849906387718970,33816470357478753961272825036923564996835226405568617964072598508664791800080061862715,44542568424457712653901311507501885,41945152189828673927506035142103870,38133366589275718217158620500136768,24016036850396227171037260188619586,2733473160643470340087429075779,30830530399281991810323858977592134,30830976061325863755319076650914633,3268289863133308068728265839434,291121134486348403863161126539186869067,4199313873395037688543783949134,33330803134422321693542959560217685270174624695805583083759645406230065728778759738195,2911758290802529200292499755860,1383005856507937219655295756560047774142849795557299031,904031575804392245143645056591249485087655456158094170,24502874109260193320881697697502044,148460835677,24502874146735860711267074377716574,297767842768886324675532517439380132704,8511587909535010598006722775602644080416932507309588598743036683955857639745642386215904472372069,265862475865002157194043504385235358567,69726928154908816433040774086217270527782901320821270859298685445516780470169545196037265006648562539,1644360053834124834132871930343372253205356,2384862337841872064374718752991332957623149,33087969522894105559717519534087453161321084562498303828239353452734314064952125985647,281815158995077412869076046160164295536,32453915510862602248077773164024690,4199373112531194322840518398837,42837340469862738669863241236419453,43162591934802553608735312398390143,43486615319706200879726026239841153,33270094731540267660116219087852158058818810203659441908356710866147336341690114282373,33512928343068483793981151826205097922149111058540959348513187417364699377340765344646,45110475893359959425771834543510409,45434994447018386152554990564086666,138791064459,138790015884,138790802317,138791588750,138791981967,138792113040,138792637329,138793161619,138793423764,41944676733798531495709248820712341,41944914447302065171209562179834774,139867362199,139865527193,139867100058,42269195287456958222492404841288603,42269433000960491897992718200411036,42269928198736575439057253054944157,145238496158,145239020447,145240331168,145236661154,145237971875,145238627236,145238758309,145238889382,32845135911365889425813094083511805543514022986042548203446692303795339657477457613735,32845135911365889425852586795734513297990783707616786388082876901516951029301474923432,44218049870799285927118155486925738,140937696171,140938351532,140939400109,42593713841115384949275560861864878,142011306927,142012093360,142014452657,42918232394773811676058716882441138,42918707850803954107855503203832755,143087670196,143085310901,143087342518,143086883767,143085048760,143084983225,143085179834,143086752699,143086949308,43242988661935772078342186262139837,144158790590,144158725055,144159577025,144160101315,144160363460,147384472517,147385390022,147386438599,147384996808,147385455562,148457952203,148458738636,148458935245,148459918286,33573636745950537827407892298570625133504925550687100523916121957447428764429410800593,149531956178,149531694035,149533922260,149533791190,33816470357478753961312317749146272751311987127142856148708783106386403171904079172567,150607008728,150605435865,150606222298,150606418907,34059303969006970095137757775276504860165527260450135404229075059882154835730712925149,34059303969006970095177250487499212614642287982024373588865259657603766207554730234846,42269848960903835281478738002482143,43568160889042846643447563874079712,43162037289307330768059620097659873,42269611266746657269405941041075170,43567685481380364176538565123380195,136919246339342239578329906315002254308,41946301012693421259463800241984485,44217594224227918884573400583508966,44542112777886345611356556604085223,44866631331544772338139712624661480,45191149885203199064922868645237737,45515668438861625791706024665813994,43893095480028267547037878207058923,44866651141003547727387346268787692,44461220852975272587126889360790509,45435014256477161523720047385777134,45110495702818734796936891365200879,34401264526974030852492955592594416,25963197756440607443559670334100465,24528084716524486840968766877127069358861338188344941469866911182480071399452305691634,37159692081219635016118158491751411,231768110655177179033293502559790059273947836202673819834275024360464309622933540134360052,30830976061325863755319075576124405,2931578632419250345192301827062,29858083932583091976360202806531063,3169281252668908119266956415992,3169281252668872081673844429817,4437086614293784211702045217786,4437010451524426632295009489915,4437086614293820249297304687612,30830500677841897104213320446415869,3763492480381300689683561190398,2614577723545570838075144279039]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 649369825356955373685904474991071817946108937754293901379025434440890148789009347468703595713568615629219803596916696611521681411415237816501665155158780435344646543747159023497153834389466992224546965808712121363931023353998387541880423031871630084798636624256546334515445766432534594012755333326121996106524861171758261518767523548614790863131832577040048774015012178551046958212618818395478504931175700540543140147313893206614413822402694603153432291336524074691109118089298174530197967280754821797422182752970661339446029758973793870135596151386376536306428936893143909123819917825179326238562490774618887370750355850929463706185276670302037858345159280856443396412640234755945587804286471266661901617036415982710191164531207175485719253784487312335077705236315220262641153860353069075945688717998320567542659449472603935483773407414507167866174292293748793905646937501792976588008398439511700901777087266599441256122584037010960193844312203632207169123615632678773072207573246885326247949595387402649351192665384612894156427887278589275181357316791148064364101252399500277191132568766084987321529319923915187906400638373091121243086170213268547530386924691851835788577128350167737262910921462029069375952950500197329584420040397665851423091180865419123171776776832858286164697239887543514472229163327210724782661185294300986926528851156021152058396713501280829358105278265250930574680352942506508763283841786004170245862413291655693606358661165750304473949856081423995007248858641772199797651557215654018435280646427290676831894480027963015738337246227002409881216725501708017171085278726114338039438234593389136778069374164841658358051698251812832570854810919615604606226721175321826846560965934840982145699126114921923763039030058106903951385030310067694247967833836751886607237798056635876418297131236713914122090584304912504001215983066587893508288415884388254956326500740964975675524195221838638886081262294792995113525148108482650936919796044391061590154554441819354579840829845252382712573966940959815013293387641895114176050464057877640268595274166829960975700149463023022482417725466239152885642651384252802161789308273681883782136163325769898844157617328344243516171747870355431578040138248683424557309390454508496863473242209560849025844431192617989496395142840046408306768160483193276079832218420196966056885244830136585286567084953076736136623678141039643456807640271058748469726998466148561529717531535831144619267197099127181395395068392421592439982108407779766511700316047352387688394231777207228148699202653247242878970877199731858130272735858341526750019800150654786517392715458507872445513688399970054457459153149164527033697947488680089770467768637911082176390657305360301821648549233361864304544196009186905506071016798296814225265341010317703853352684719595905586787039683230876605416136793347172017027882645155026258090855875563666532171935320464099462256109914398459257643253808735304694968257166349759985972053696420989806610392448678518995812481672911828453828780586386930905497622489379226782724669640666025066477331490881559416111193962206180004576948370550460247954505070483648352466249512274830320817200568889365897499545033572039524777773855596034079423837771594532322075318611295867136794975590542550475440139390435209587007568919162584595412374234248149046930222927709724697569982856396478597779869623353225742937205101698997339910928810457466405957687507331276807248399028311381172380896719246257315355853098589613262170400280940669575321142770365272482694694646362300993548464574697624971424894548025011604440699218090604970398533819388016821718593913396044025216296810135500795065210981775296538679439777723497794862296364715124565302460699917542344043949869024)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2674044787859293618926168249344,3941811461496542637806823085057,3941850147122770305940413682690,3307908780684068547398021354499,3307889435804919377075756274692,3307908778618033211142551573509,3307908780684086572792720856070,3466384448673483194015612343303,2931567749578026538715247285256,3248480404358026903089242706954,3248480404358026903088705836043,3684254645279851767947855533068,3704068939906147500669728920589,4714380351965818014969986159630,5051104882929962842485103203343,215350837716757361802056450171237143568,4575714142308998702819847902225,4199315081582879438439014732819,4199373110022220940639400629268,4199373111202938668743985861653,4120135278462438794664872514582,4595523601084369933855959290904,3090043418600422826864724939801,3090043417567351111140193866778,4437086614293820240499064181787,4437086614293820249297305211932,4437086614293820249295157203997,3169281252668908119269104423966,3149471793893482829642153792544,2931567749577900431328611144737,2931567749578026538715785073698,2931567749578026538715784156195,2931567748397308810611199841316,3248480404358026903089244673061,3248461060364195340917863093286,3248480403177309174984658392103,3248480404357900795702069695528,28559851265248772635984480359683113,25962603507745050016945417319617578,281816538684205374286563181400411247659,24015492156778941549673108507726892,36348613544294680262278551577203757,34400789156790314666822143133881390,4437085405367964597072870511663,4199373111055364716153771660336,2931530272877618485211369182257,34401264525766285732600836907078706,244597423605431251003163463579737822260,8511587909535010620249660742709095435366166519605483942659081789496143059755824014901863649809461,36348613619248818930118715507741750,40891863459698679883016460899718199,8511587909534767630986422617946444156223498696389315290419954662381310203827809647407031256552504,157130338340917974085266258838436898182709917422649,10397551318104857167704530050837796929468401166233147544634,168823957093254055133703095283208956804547094123579,4549711394572603867728902718383357571207631933,26611551472501989533895802172478526,35374939035030261663501614721930304,354244615838900883189965544579389297730,2341300877963929563555027906908830953804867,34401264525766285750615235419706437,2003742094175692808218062955834783149036614,372202987712335879953086845153663128647,285803330275256584802972368094839116872,1211817838318193487078821448007531550547871329414274649172823108430506409209134003151412465210698130429007,354247131342993247830427383323773178961,265862395022569459069324686621476656211,265862395022569459364706811967606887508,1481023850745307100354381416260042961982549,305740289611161948329642283204863235159,33270094733350513121612668244232880116291787384818706461344866921373138914670340904029,30830530399283615249872336041448543,305740289611161949215212099532488086625,2003742097826675095729135023214598039180386,212690516020761455292052988652118086755,19983776343617473274592404213491803012799566951,3746884554131760994724474461358798584930210921,25962752094399687247816819930993770,2341268975356205881830385713793776831861867,3961659608259324773984574411884,36348613619248818930129712503493743,285799435537612702230394078295844394096,25962752094399687139712835882325105,350926170773647339050603343604129010802,36348603708474949747403141386605684,1287211732179677796200997457331281552425248336926643320,41378641290188386404907991969535098,55660805509654696436816868863805648613869297501200990381335310990289409150,1287211731689061390534399006215223190654449637381280896,233962301564917945138872997732151694467,34401264526975211570229864594412677,279013818114105099019368511695065299474929395189836384693806355357464078238617341957411975,5620408538847735341439116704470729969573631113,2068999877609126981555367684919829447742602,2945653665003042088581688901435088437089419,200727544564406592507241439458740343949,28559851265248772599960081387230351,334986226650931677965469251263178478738,233962301564917945138945061923259389075,233962301564917944991317059540984763540,34401432944849288871359028661458071,37159860451945310204367207345001625,275035232222826805882125453709890732754125745983457602954282643542318802262517074953147547,285803329859305104825625751834766808220,1341090720299871455868478214488672755377476238050759840,233962301564951795799655930503409702050,281815159470450015765102546134716814499,34401264526974473646414915732411556,233962301564954213651331188558778078373,334986226650931676194581820187061523622,233962301564937288689946671139265156263,25962752021863400093087530986476715,233962301564917945138891016524679582893,32453905642403350847595833979311278,265862476172013705378482625205320029359,751327671079381300143742187551609514912241527158019248,2373971972710146969380657909356829996651697,36348613619248819002193903611188403,244597423605431250855607527588131935413,12359181533758600569914420111593599955172474947752506594487,180786690887019922300633359198328100025,24014927634359181999515117696554171,4437086614293820249297300526268,36348613619248819020208301852234941,3666789717468756055520180534594975302442822852179804280407148453795010,5268825141150053860269454464195,4575714142308980684023291909318,41378651200962255191273814338540744,904041075565377917918433631717740013201130757940319434,116933333724601831631168808249352161979095040955596,34887794776707664004217072038155469,2931567749430452586125570872527,285803329839493228493781202322612229329,36348603708474949747400941826479315,3248592836820578435619356939484,41378651200962255605637966211028189,24502874186631445776217964878697694,233962301564917944548577176378059789535,2901980534962489597410538748409165874566368,10544766676478624438165159962418319496776630366195948197089,36348613544294532688325962169226467,244597423605431250855607595758121293029,36348613619257083251618719209002215,233962301257902770029004739477326796008,297767842768954025997386648549674226922,36348613619248819020208303999816939,36348613619257083251634114519373038,3049099504547007381474554782094345973372143,27098388734991847698855393933858033,334986226591506925170187436274468263156,2931567750906282192812317611253,265862475864986437616253205729169937655,36348613611995263976402144514282745,36348613619257083251623117523522811,697754600885477211883748728502318361937412927596475701243161384189,200727545010072261828227523482348885247,3248480403915305045320213468417,233962301564917945138872986736766784770,348928272010818129802198241841128772868,334986226591504507318584238012697941253,334985658654310537019091836544430642438,204715715527663444600999124053932512519,3248480404358008888690196354313,4209304437401512788352527504652,36348613544294680208219958858781966,69726928154908817161637957641319058145452549276767374411754389708673069089088585422938789053780628752,122773598881571716272833370654318131046032462885766425609202884991156592337990448356005134762704114987,265862476172014912385984982352971142445,9853875769409513202879443412177796616154703312515311380002767787192184570166185574300426947938546129108571451,10705403158379101695978318107988873675376334182,766340952269146295366925329333061550943909154767803763,2582563900254564726348346886804486562780689844657019692501668352873265583624931404974396070611047829522137215237668050298,39593640672917150180254835660723587,159524073437779976977321545282227836293,1306780003534424239006158116968543304553862,159520990699701616332921998512892417415,48213634312660419447178954365393538345692219617198451809326474,196739779833637423912041247776539153803,159521477289350709563507209665319048588,22150768283195457215260247317845390,1306799943495942995746915723315762636002704,33330803134422321693542959560217706224819814621610119603799414962979143270761558873490,233962301535226727747097546739365713299,245260739499398512666779906751748642197,334986226591506929302258110976914888086,1916619174176418886498124183801709743576473,2814859607507293618933214021940750292456871,48211672571681574491237433517834298457543387977885536288347569,54458607832978554787250,15543241089980489887934990971503720415170825693656865652194098504577396549337719674299,19472539494489998071428965891216829,271182714529760371142857923549102609855,3654440102104820772688638350785,271182714529760371142984030935738750403,4529546315303670216532027994420373728319671206898961705029610475008039058314905588955085720656604382149419326926252774904,482207464182239879326725112017192407753643420168158420548195538659897619322367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 246622726251961184703492510053236273579916946049717590085353742941440442876125358432203817218904108239436272844161101971622140709392619845725651828010855350172447754914943468878006845575228060600675060742354550586159391007065345392982445455966223760147291365923962186434961659412563310460164519201218948527878541926571560202817667596905440223310571128754370713318608240494976715271996103198773368270379851755827947215656181964566261286331036066508352774596353499300264404834098817599583463638104631131896419079693740637901081898697701948933290015555243546229263829730383183837949455588752073691045098365115164382032629748171691352486702167368896520336034150755319734307599027047700911388204602811064910023231257201776204849307827178087113915253431572031961535808836531591426594631579092812885847439188444591655012717712692313506534155263483414553363539433941585604135438028632252238590163684566720577068943733745846140840563889955983316178317597519334509649526804371808910285541257599901086021278392655012344082013163512831009309490266935673098510487481133130167305512126620469827375022083057606183846019802976441017312246819539207674166001740667448585157375561838943060215745979395103193745319131769837684632454219072095519584129987883253067419441072522055434617623060572069491688420475533997154589980916492541253285159257263990615921742950480987273252737905174109938712643117109519246183403946380660614382156302919473534729874805322753769495663746832700156758926806454444834015373415725615132531100705882117833403576361627768283751654117257104642731746107345914496953141983998030842278704248227943852636422983688744043648006451797208369301014664880235496295754308850663275282598423796014616300772781420862293370976381018103703728891177601739909320596066151120438300126461676635723823084009783550245171327554515175572285463568036961552825375200577351678122456594197523346111472820771494556556268539082356066696972892100601919051219461545286652392947161727396456954308676837108445171895764370189195406067160976659485419826470682116855816340349030706910680897804941955533344045421328341910346433641227847452412327598909123267386029891202294177236192798062902230772597053543197584639031569257573983786300199034647189501414308926322062735764849277797859349729296744195588619152088133096553000365471774651003020794290325825797628565969310966328469593236315756126112702867065941874615928770800749459235513746684523684838231824431924038405434010272375598266072757439231644127469026459353816857936341969979540984996620475495409466932295553319070402761296903827961618194617062855694318338715969471834953898913976416844669649149136616232573471835105287726673727277735172629812136385127832006622986816409977192694325820223222036578241223356334117481544120268397681837281985693740289240665125611028700322000680959395850679200616459229654812462316740753130748511617806370155727858536428303516019996479472130830372171031352800441577080597333125435243991818989039029008008482933393435666579325119931586832209419098979320506680644182724437079014257615879294775114157974163187992671928695119045861242789790709892893020795446345905358652010392270509260873693786088236038310437084193030026065424133752881016912675111810235979265127753953783792153616331775756690093767338041780649937922231084983775316420535953817655311909714417167810443365994024144938234256097084851745510191810939714785829071880987035071094658406571874306325441232130830843861044218047679077109406541244701168787371957305225293977182231162736184729608291624484215894844792480433489270776945677952571824174932158452686300847847856546303884252929648886796079583753434042922799073474)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [159524560215610464617411733210398234132,311059148814575586827084950650304992790,353583896776798888393265819896591226428,26611551472501694385977411231716925,26611551472501694385977413647636030,11683460271360928952060639893886529,24015403025094932410672598896252483,26694028034413431390224431605913174,233962301535207383458027994200604153574,315254382392009685630375891312455119368263838840369207447049549593611085155570389783032267619673513719258210774390540,426755832162624516053374735,32846217878076471158545204906385761789052187284700213344017608426767414496349308491536,33330803134422321693542959560217685270174624733919867040544515218907237854202385831698,32845135911365889425813094083511805543514023024156832160231562116472511782901083707156,19148843016445345784024781799429911,86177519384,233962301257902770029004739477327877914,28559851247114885305742838762870557,41378651200962255605622572242147103,571202995445013030187348880471954571871562207884882215567168167541285101790971816759848957863376044070688,265862476172049973448723401007897777953,10705577350383662167171682185311870418917300004,7847311080477194340112942255050740625309284784678437132079,18198763910524707482551385674676680745219266478,4697656368543111468804175977865245954889966412977432998100350625827315472154111849569068500782941137507817406,718439134582247343586396181482980731453414283347498943,80354307854042873687080946806959950101296543668770527315793858,3861268156219230994380599883135383516278217937375401720719498821645220454798038985,933974821350082252575325881670496615520296517824681933,4404019105952828973534647741796528216053428669380845770493187775728234944302333823989822460253800824391702514,244597423575720689470342858369760925684,7185676586777290845122748539050456833177908653770714301160213747144703]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 57498103798099668406186908861823098704648528936518611313424332943011543850641274320482738491842138382743493982811143109828212476706904371855836696042593694646891126295983701339301124082735499619869295677464659036222649523267206729368858725460815914576367099100690942060580951323958966656703366744670313343432227253043314762401228580717879178064322550096727665895632324787274548837213283652364461732280263221993937989350368069634733156372947454820944747228147935117996204599806666699986952551080165744521364693258191295403824144913850208221260910542626900789328809026079449710373031546553566332297203425724584874514549985603710520156020091991760684063216666460505142651448635802974715768417690549619925913910661197897671587199312548179864782793687772614971615159741755229372472454224369025369395546328764083939902438234329401352259809519834363090548594952181445271057105489053510409609553265507803295792477364421812411730290395626447176741357292384494749193862181968799906976632244345987408945035726102588684042803843056549253334102525304203302242057863954735621993539335666791752133459154232751616524023581917808502995356475947963264193993042110061160999797283760773106511466556187263295602490132646544734654790850836409794294167060037308560847452026290319633368487914632746629901307167978952158502031435298848875773499127343090311035806227212344760713268258518325530873481643879012904087430325619710264988477513185407946461596208951766519121561627911453843972209191777183176505319790159446065253645930997901324854614835923701922378372942010377857259054991012599193007662260263021048973159380220818809245373684961450432948949080876600187156763444420874096653298863244492396349400955933262878375578254431988337144826159280110030311176479381395219373069804669420407589856371490339871035841499759527016838663486078431739364591079871185785459822206318275973238684163732327369484139440490053788767610480168439469084496501863776601573012257683313303574499323606190941599783761610880200475633253339474058250258045597165731058473102934498541022384030749054906222030457569797491136435248229440093942288361065518018151235370824811281314318220935185875264337900202645623543915053167108788393446621008715583036154873380068891639057794245532530180285216038328851844582356466973888467253785990645345020836584946486266660506858006350728273087911589645017606258791617944757143245496044490779809230340036610194537042216561338725190457047128842511374342909206774156875823626157339812765640230892094671977401307704479089908824004493089172133682200180017920780469812906918157807552795015475625010494238844655541885713775649661106262022768730535568602460167139983998164284174491970747925975514459903061697801078919271988710136964340504857747971088809905084718254128487390664583850671013711835001988033735013048248836976580653219825856521534375388713905167773586666070353988027860)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [334986226591506924726925142144591861925,271182714559505990934475874395163990184,291120891097433160043116039172976744707,34059303969006970095177250487499212615738369597637801062818569716384830509515963537669,354245183993966258135752028319805184263,2814898825899734948486219871193763530479880,244597423605431251003613933501154859273,334986226591504507170451836862151268618,289791500574969112473386972039515609357,3654487252573113124039948343566,2874788520368320758998605213999064519350543,29938074632308680851132003371260178,289791500535351403996074101564446775572,315254382392009685630375891312455119368263838840369207446848633289239379573617144282173043846004915893535115556526357,7258713083013303670230472422430194903333420135508447861016,66088858179353675268031404005543874539000007140844163016268062,180791640716103037802978328794078910752,26611551483382321910427464744835361,233962301564917944400877120798183135522,3971604240612295381216374364452,36348603640774365979214356245158182,362234832558000212017263669949102102824,36348613544294975266037752501410089,281815158995070158871328370235706612011,312389269503781738784198393634795231533,285803329829580036330057194135986018607,36347989618887069809970807240137009,4437085413632196007489959270706,1229735796255615920763281038154074958298403005010902392388557309000885397551991811527658913480127863494966,244597423575720690355480296143245973815,200727545634048443732645679314963470649,29858083936209869543314678160562491,25962752096817538850997489246411071,34400789156790462168706140703267137,244597423575720689470036580605187496258,354244615769565360657607717522465986884,36348613544293647100473243922864454,19983776342956023431633318785236459290443028810,24016086405474498940258565040118092,1101598100833398757870815965617958307343295824754350413,24015403015424706445376282910923086,289786957275600183955413390601866615119,8511587909534767675450584885156743038876159819252165510523941982062932028941570758673523509991761,244597423605445758851427173781705496915,291121621264178891503251327662302107994,25962752021862366931282223063636316,1377018814961397298710094143134070100016189727008233821,33512928343068483793981153232349476371761551507293626865294286974451048775972596128096,244597423605431251003613893911219837283,196739779833647096794409754901029820773,24015095995414188626730668753361254,4152127990820226573958276153550868164364326363594021326639509989857640,252563705030939839788697532302248221033,157130338433510667773913501818234581623533955619181,305741506674584039602324779197553580399,28292005695212057987462585761693122469964335473959206522738650434626990920765837580656,116932263533857540553524040141639520911905914100084,85175122178402979966277920959755659419814730821667806757034358,36348613611995264102518327780743543,24014927634359919941346655232825721,354245183993957794326849152608494524795,180789044280397931634582743388680100221,372202663164052316589805480618274986367,289791906767859638938543304787067804033,4437085413632196022885269641602,41378651200962255605622568215615875,35537247862103076625400500556863877,180786690887050145888953636101090941319,37321971167507476194809173950994825,271182714549567412066571908728794913163,34059303969006970095137757775276525814810717186254671924268844616631232377713512061325,163707095806951563424863613256766459896982276577680,348267877318712142683245419468543039890,3307908780684068547398826662292,281815159004973679185611412434631170454,157130338433517982908890793244296364134971775293847,69726994941178295164537827634281655583337001117148246784745024477530390773928945936297033118149679512,34401432944848993723449451261204889,265862476172014913714006429475520649627,212686864563100137711684613937781184924,4199393661761154389335370635678,354245183993957793293813470082250152352,233962301564917944991317048532981881251,2703702151933648721566110947748,395349592143778055091302697766759102623361113311573069920608546015075724859815,47597880610446637992043799785390519991574956017806641905546730645401016747,34401432943640510751799977752795565,3149775534307570989224858968661688172233312765222063189304682636573260372008933807,25962752021862366931282220647487921,233962301555033768375573541551139199410,5002634209217168460701971743419709755276561621007481444794,36348613544294680064089377620138428,36348613619248819020206098801793470,291120890849837898483404235236615854527,126832664939098858635375937234967483032007880701820109663493176710201249829184787065510361,281815159004974888111431000675795245530,244597424051107799771622916636940868059,22068687851210498055109441380162013,334985658654325046490164494525854915038,4437085413632196011888273791455,41378651200962697913131583367780832,180786690887019922300471196623978011105,334985658654323837564344945868183181794,10705468505223894031500763127047912688639711717,233962301564951795799655915099240569318,24015403025095965428340726094666216,334986226591506927531406708697816898025,271179956122054274515806374113321949675,289791906470754029510015972627910892012,36348613544294975410161736666749422,137811749118911575942507809860736309063429271249244721805389346430801631217750554926542298495057304063]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 87985774058943328602419937638719812508015833608484868161278378715925643566408707953199434328409475903824607729768332707585553848231670715617806906122043676944547213724755629085236250192446090979451715388143809346690244976658866933281675261077327385405174320729023391173740592926645146951051133443574746833552860270844179907624142749908293215548860069506158577472722888051545512067277573786667463299968040165175541234360746643482738058166466706844782539686173246402040561659869453850165789769145826405592668256458409170274565381076712871632054026836957090434046130812845349020770677430903813237143433477909878244520802027625901868316819863991007968272525546043098122220665057846928349828274440112165383987916981668770943753919226014286135229677881693463942136339364664063250759899690542802646059460396558673886341515389547326135486645467989502772360421380990779664124496626605126218222130579493994048448126881307954651422273101154129900725245175794903602831232480254612422801802066302332329425046834526639176921501099938494653195562989417330660661248653494726841945842233471771283981492950936698862720800305635646655577099202205995114053161722643576344430096262101539043327535911683753418397177251580463953671674448482276061204171705345645521086489473643129337876844380952183846786728561690951032444153925739531053875252669769650489704574404046058484270934219800892251480336264765864029709566692775987145172452401892785612815173603834930633348522446080318365057575335939346740633523335481448842965790268390177297278423747461193989387338000484893022167075763514129930038464974690530900618705706745816618644645531614916632151067303311826746300831713740169941252722343402970093934893108392059530895743500068582868262332735281781251159426597337498376497283006562710383719716984820144781482029028296023793665553869448208178963594985957312620515778235351775336401489918497047328436654993781295373602345108345763504507225865160286500990975941106135088007856431745011624217283346449553130541139916877155866198122058459483639640730283118308045621365913651115817938283369913390282818940879247271431133107358182358732958988503219413122879857055826015628130370434532001395515993237866561407396832108444616592580228066827833240502769244530595015639297103572459826930703050197629642147325936944378000740188079294409136562106697675585234804204411976996891885101248643927776767724900754662282801215287884303715818427650856391478791921750617500828706881059811062796628396737186260233277318989048972646077441826892758489279876177301494189320414029255653711109222960835959602864361283134960045633740433378599304990373708711172559043802911527600823736183350873429422346196579694320774771861521011490774645704553728580321480611374126619817482884797534689743580486722028516583895545717088202643493980393958497570575768873882506881425635470577756840390745990756571236858692880767847235110647462768049408339483343707757090245390310867153186975858527835296184830315919097187633271145318231044919826571674626829550462188349189655766078891197045482044592772997146705232724117336038879840468910609029392643500312066262101354984840823412306038914744467587366713725463144080643169253720907658861715518419567213520026389869137279642108329)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2901971893276794588750624522022908462209548,61873882743089940253562598620828544181005100395953135930481166,36348613619248819020206103096760847,4437086614293820249295156976145,28559851261621995177147189905332755,26286993318060046896767398479763995,1039012195988130814329397292229790546414001305711586339162592121872718530740699419849491126813,334986226650931676194563869560494889503,29858084070418344448892475129993764,40891873363221060489669272447752742,291121621264178891503251301274023041576,9926833213547587642998737987877673701595065294610221232129758154232336373950723501205577078141420087843134215,244597423605431251003613880717884824328,271179956122054274515680266722927713042,1287211731688832716795495031873921153460197619800644371,157130338079581116289985518898565199675111931026197,25962603507745050016945417319389974,157130338433510667692704632822671412320158199749399,34400759437766595860423767918648088,3169243775968373949579543354140,4199373110760162767775937895198,2896650335486922270927977336381814061734689,119857585710319015125355296985217002404918193134370,29858083932583091976322824780815141,272548616040777872671672061830769619507630072578720858607203113805389642173620149103795031,30830530399281401352353118770600796,3169277630613869768457377848159,271182714549567412066698020513477565282,34888101777375073651259213396515693,265862394705648344612942549387177368462,2943916169519694873247561717574021342166096853,571202995511827818170477620450844621975800800115221979701584163815845893661914143807692816368042520255469,8511596062155553586716669360639152670818162520846401547066936762335585086553822331118924467870710,34401264525766285696563237355789303,265862475835275876673440246468148993017,33103002145452433817909320525552635,271180036974392908297564157524103142396,33103021987555305858152680596970494,372204529363633854591404245344308796415]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5819761127960970700526719682409996365120072933934978093899386061039576024303406627740942207916364294026716758800822271960125149649239082608738507167960176687545825323932526140573474764894583561443631069168198414294132390144897527120408015723911267172599704385521823868231723721527615488250709300095032313922762349744362590871592688177259983799652817490548938649601804051082608306494240451429485872083649667562616562415313442344924907461279430187607972323375385544265409033981521948533698785506815836433064343778729219036696380450957339077161080467189989738800043506314221411270433039509780294554449249180712554107571212898472692905796157937582468609745227645437503703605574696376663300679689593463087432254100981622906573215873787814334236699829965254802307734728791597481130504192848142832583045802731017699847592131337979417364223432620756934766615623715445557589293769522554528515927552272413300091018635430786624170658900055680617813389180260964418046279418135666342108085492076068394233728420411154452807145350513502872460647262196187347173541411629976569807805341309420795270202430551603638171510294264794480672754543148115856674605365150474469475820702811708011844039196211124860264718525335093183619139125553548879387453139701441677423256442667276203056269880204891919638411980410778205807716492187493719425485748852077379281784267747086956185489961039692565592989302905727064828480332973336218245976021068386134769192270624661014507665067734626384775566293798510529956630913702390533186039258084808444991646646359814328524443247657577122486824325672809489678824011914294014449285360443392067599931166737471905578541842367852380251438937823601282069435431285293727460893946722660938681931662852928560601915616453448830358568532726707880085242825897068653272716593156321998631389102066938550921792164280762147495742043257685852504418281829166349209229087102744010355242414746689732369321053859695820342538001551094664029596933873041261707802756457270515842035051249221847294545904306589129736067912400256725215886455657797932314574099570850328281910268004118053436247387518836913343400007824835424319424062671619348308488129552464974835536597653661497165491212511276262908959611851183837663972693261348405266142404049085884745914884909037321127251323257893741167410592467300646510715966810734343396361784025528298173293576078559359721148187341226308901981214150054721641735748649959761228310199383769676668389650404349465627090867940558316753822273207171063722684615044015893475226094870608145619433623936257451907073993845239091307130138850817907901485007652022610178633602748350989988535245082904782693497618031820398412648270835444071784969354832587624321856127302173008960039937396850977312978650492338227885168012493613224960457433432377331901072622736112332973044908128714339837740925716819115116376795813758889005942856707455285428799175169685442259602076996626867404609716588841298650447937463281345580584637256107041890474778061378269924894320043889790932)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [233962301416365140424627338351949650947,28559851227771334232054041977854980,2341300879343272075559443289259857728183303,5620277838513471104152997434859958932336876552,1287211732179710479923571814735222447685150040179252233,35537218121317955232211248051067915,334986226591506929155026502343768939532,3248491284690277327364642053134,24096760494052319702537154843450394,274537908986417019240293607279406910437470629947749395933356751037978341610240370439265308,218001829662727834746766376423557012510,2814891514334511264904423498508034680888351,2253109510309643532838391467738077338995027710897405762678579595831252155830696668898194365480,233962301564917945434110974904051735593,2057554056581532868557504320824892960085615003283615007303331071169057184611467693283727547439,2204283809478437303023437484873510472711057365317604656581641994399107449024471998330182212662,2177924133907869592566920800272141586537527,566442171894024490609055346936923588084070896430458098307004168298431449470233874241120339691255995299454450861153342,446098645276458582848674879,484814970777868088527395905,1426203646406363384273394834498,21905774902143333542426947486850115,32291319492581300620417374741437508,4199325962653197797241613720648,4199373111055454801342875606089,29858083936209869489209903001541706,29858083932583092084409215837707339,24016086405474351366305971874012238,3169281252668745956693143198799,2931508511770089520916028693584,5159836853209985630387390553169,36348613619248818930112118437977170,32453915507237153225034192329907283,5476886125610784634690838174804,5546266388730122256313482353750,5506652307472990087516710378583,5318301638800411886760642354264,5427395123654208079483262868569,5397655544949697129464526445658,5516497788721093635854842371164,5268793707455106104864683465821,5120262671966055852052971723870,5358043881839388128300522249311,5437269626206829298261298420832,22068687852418981315028874801880161,36348603708474949819458535864704098,24502874092334789106400322591857763,28559851265248772599960081120140388,28559851261621995051026607250611301,3248480405686318590380841639014,28559851265248772509870494774729831,4199313872657059819408840694889,36348613544294975211994556972964970,24502874146737336648951355551456363,28559851264042208053658877703494765,4199393669877974005338281745518,24015403025097441167866622859058288,34401432944849288853340232105466993,2439425823195492343089745482477069460216947,2439425823114748954056358815575385381969012,35374988619123491063346348387081334,265862476172011286936547585587996531831,8511587909534767719926508501137580340021063144136642384247362024497717762776886675957445612182649,19983776343622017019636671540078572498660531322,4536115777825355249546074102908,1269232338635846822229556890971410757991748189237451901,147926982216576353403176446289981878728987998475083583524508395723034080477477702415627466780855147646,163707363317855402327695093332853109212567240612991,110356576607101796620902541725073395621210079108224,8067487570721884182546267323451811446933247580671379086466,157130338340921962499440171194290743612240146373763,447606166683197760683615782468577704922341420401486074406953393285,48260448259738532115637536348169114435010262479134999014842332970885749894,46935312961154743868450063222611925548139649556478284796251128319916285063,330041766593454182076882056,26773830569670458128924066040618121,3169281252668782003083959245963,28559851247114885305709853414300812,1229735796255615920763281038156792148228149062811760306029954607663434617425821754045089308473419269315725,54640135883517718326744414977973489613991413491626256439024782,889030356285210478080991598820810849381032338279996565,889048991724709349664006518457084469592475979370536100,44542112798440445962242664922520741,44542112798441774127815972010237094,21905774932368840270103697900543143,251166266672550398993835976663194941416700319276218558451435946540960059934959544210726062,135573314735,36348603708474949585266953704742064,388070205934956382462778547,33103021952493062383989320865029301,26611551472500956498200064340237494,43246662838957413366318060544302265,34401264581377316174745946485431482,153399014568355070614761754863914455798946791009169125080861620365772738452983416604065721488718077115,28639099110272646389825202401942716,271180036964461581656322210144965106880,1481023850745346749501718801246537436634306,99063209155,157130338340921962499519401775246997032646273834181,2703749302401941072917420940488,571203542558132592495681207731280526856410461449259523138160055275173447076832602829781012242076243926225,9927175895586766201278357311598358820705187202468780071755502923012720908793469007364448953299362409825967316,50910718856906108610012482599283492216062647949457537786404160049392295129,10385623761770341198625959405952219,2003742097826675095729134933127210449935580,36835133924360283479665671080615133,1607519174429357925552957413494254551354170975744793824,69726994941178294982382936404111776123854965321941855671573276933637879126801039628615917978836868321,212690516020814654078954333288272796914,571203542558132592495681237365009114637691162115670963014614472250448001299600968502085096605759966878963,218001829662727834747757170540064906484,11304668902385631366669422749152641417558049668542100511993,571203542558132592495681296665032815298251034823301212638818244864869207025763542250340318782795142470906,571203542558132592495681296665034361424258777318259936294140949860589627050438754303481674871552902503675,69145772936282286451264033390599616595602835977018108592777306226616859238705344310920480418845352809450890140924,571203542558132592495681281838219847432435858334817558996369277555852994623705984170670643210626865372413,571203542558132596474449335378627702717075078605864187477646722622190965232515649355786524119833342713086,69726994941178294982382936404111776123854161656760296945601732082723289070260203023920418942918139135,69726994941178294982382936404111803087094248525268321413173844280475594936513456103449341601979636992,566442171894024490609055346936924316584905481078859693105219227118021440372798518793440809120909647388561402814340353,566442171894024490609055346936924316629375071100172111344530965251279879234134814935577987613500709221850415524027650,69726994941178295589504058502370929787311071044742865413330528046676314919509116980689634461519256835,69726994941178295589548522664638059206353722302986201569946183720787920896100268692948673103300992260,571203542558132593490509916925334941400131494491295443060629284924283255814472361079069820692678532734213,566442171894024490609055346936923891670554896721937847712238847606519051207638772280057713779536078836538026884668678,312775659453718629892916666101003890122566665377425742991419794001655844933223552695855913426812073986738780763841026784345267463,492563410275784842085731761341556063283145104359550493656761671070441082078398653849367780907171908834703427240533256,69145772936282286451264033390599616590174308798428071389153223611678038531232639255513695896201600356366896667913,315254382392009685630476080891407124441160225999574081046762251231014813434560475366355481666531954337129639899667722,60127369418430766856168427898139167881243298804612281835937566839062757972845850379765937789778549213320696044811,4679299420636222234392760908098093769900781325002890536471129269853408334334963704211915150332869510779444492,38674346646290960625305202444746637101097995807078564581835632677650514029038591760500329939800211294616931679373013981666573,2743954517935775131538355002810738631939936079785675612463176459206105851712288986707760390027520399816548731191556316430,38015338325884277734388842906651546606863829432674272002240869602457418983146468482359113797086313464635276091585964381117711,84176445466034819109777082056855977881826303848506217749619682588183826966017388895013122765696240193555250355472,566442171894024490609021972139488052409342172014499044756624031234719958406004910769231767014818178025131615848045841,566442171894024490609055346936924316621958949634800875640761942320801570885844913886445789613536074271093604299119890,568904797281299145559889536538055942341658851126984030093012763981320307503055450169238973302879627521752094957182227,4035079456979229426366314588910027270476233097795491677502425999323439107393798934587268622577420795404816283551167749396,34401264526974473574346326309707031,180786691213895330036846605238414875929,273045939277187659313760062313200281640078074989592072327651637336213162953736499527851290,74124259670155416719351495777714470611324679085475999588130081,13202983128245516506623520665225158532456881443,157130338046908027377295470728758200235519865429306,34400759436557670040780546878184763,5538029581334500441439486294514349706991016596150434819814438132500797626465084496016912029632123998916872514267494554940,23775104400085637417334252099155841817426107711,3416560507910347516650828994366308148513978122931840344722627068008428873413205312,5659072544369824281579607505701990888600221555189304671978375289838640483747123927015176655567130459765430475453717093697,229281494473126434804126895660867362794798649625517716628710626626569201851231663272238412,10397647078612417612318960092557227035223649143612059950416,229281494473126434804019008154566597920644759071063349924377414581660364254622982982868320,1595471651057511637145781069908116348316134054427729249,2874765256281948949406737514668868608793961,36348603640773775629360802011061610,350924061353539424318362089001740213612,24015403004543193477223899436588398,5159888844695209639769773317490,877108569188086326858592598543887985618277684290802119848149228917,877108569188086326858592593098039994441630826592665193215326002551,116933333969616434252208668891460359412122296524152,271179956122054274811332581657615801721,343610791872621556206735088097146543483,41948588632787515362061147772657021,1287202231928277182200142455520274339261030427176410496,2814859607345034342104000622520375800077697,850780496270947030184113091622970377538553910440664842034571484547,4437085405367838472092169280901,244597423605431251003613896115611934086,354253297730329453048529564755265068423,354247131343001714000621606652441075081,4565831178013690097371721866637,2003742094175692808221605343241459750706574,271180036964486970131641859677476363663,21905774902142890748511584419683728,37403289007864836591427369852738966,134829235715175826989186813722765879493314447220124,1878274002723851753911762867937708529783759576480149199766942886419939281490606002149833940414,50910718842085116909998006795439539855331408896213785187715910640540425687,6214689005966875925921353368376462070275400458728755908186639197806049,6214689007172153018901557637997595951150678966070339354522053113814502,126048834603530597456105435734455028874344626770406996419802068610438878614311571164780304898675809776,7098973492261080727726806798145403903676345151459653604442187705725138179080858476293004756795926282314667086483589421249830793087714911804306040333793281285631]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 110679290313320155539018813269863771346587149295437137088036047539458243583706589888619557518227260777894081139914306200773630575597818902995865083181829631838263132464757673077664760152810511287822805298256444996046729564302869895570638962739613572053911700098168189027972587278044917546358247346306987254358981163840575646245574070274863750060894118510039022419763942589400249490545510767398272833800222922176383340710554470157561131861747176805001808652665795219906115526866486899080029743701200055766804513903113592644557828618253715939447426902136390900777387416904699618526263995121004140521952136996725616081284657155855452633842578045820552295596087429373987238819942054545332047329954206194596284329844732854080146614361029707914283543884304438310368167249937001254647044092449123896296250933540524795436620476162719801644244024763856603170357625984208980682067343625023699200089524121073041027232544308607632397001779239486115149425106069042761491241331005091723207471251450805604657364478882539755325996467837922910192750139123156865677915920686625746335448557258835725857866192069471049583221922766012990773494302818538420467058279572875964739883222426309244727585069691966077311167144041383792262711308736783865132985076900675344221808042097684767870087134702228888680773057867176599732714523446033844925117210422199720774804460683148616060295022812366995673115915282593214187677666408846324066022931114664486002822521637463191735748808658565188001031589306696813521530633519106374394366564281633050420261669776936681975232306713141703548006763714712403721586646222528828451732915533140244688750019023286089085917769946942734279257190114566867362821677450621217305699471856185710169945778517100628085763296835538941676259199043754563262535287165110135587020197266913474521398162753530132321506839748803169444241617961357203179073212900432420528086025058613039714690155682390189255464214601089249754878289723002083545453731786724734267464375956025727547995111898565744374757540865797188519712019769579048063684867470488945866357098984731148600897171395491468494809846995852344875664987560999495246566517433734349743161866779661482300825189000634599599446864596091977122198699918906864203414969149738742176897673853970266863769464570464215923843402815748262951431621294385285853755195579731438743899864441761814352467343828627300808609999722818864481960548822010600970651181965753051310663146171652348610017011617246763685216153017610236667139909464566667355834235325654571501102980012606874844806538070018015650736219774456487021789632063929616555509222142448639718929928498762051468073145235479931187123491483914093342674239649571228040724251932742531735712475389814919067178708192731830339046949350650560561278038588078577387396123890350109710213901343124816243513802168421511315028105818871640689837738813799437075763992644845500611756614924210591486169315700587335793743025241386905018884781673313678427498726628049213051381931588289616257210805541553455805055702456954265681344775665915991400549124677828374017249826464062755731599640814100990380130061188240416204824040562325843544052156017455754381025790594428046281602033771997913896902007490460680068868096895979435856445720538986623424728956257989817804564594906148936003652222686551168121346309650776197708423508269479587987355818047119099922211593699581081617943644155771216739927222353092466515377551210967816108515049175200515263344673829352936123240378153600953228328432857650627315763416077435183585441574441426994983118129660529659533405799175272580263778613309675866919214362753771572320077520175340750994477282043594035234)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [107066489577455947733575308234805715739897082639289666769100344,11304405529927946214472094841285654218505063069655589035804,25962722369331634455210688206872352,8458994099313941867413203142889119121327738276888461173570459640737049757502075662247835886117439952061046653,5885453406939128413520407014505542391648959612056645476222,334986145461851585602031137876040490879,43567527025054892691789836785852288,105466613943174529433929395930560993932219275842510072663056266,159517501818215266189979777036874424213,34401432877147967107293308478726038,41378651200962255605631372899590039,8458994099313941867413203142889119121327738299926529336870922160828075807236950101000978602228867897845981131,4650381185742125613745264079016087243134846657240998639167122860166077561913622257542498462927069632189781956954173841381,567673484587661818084338942547742765430360775341407077953559590641636627527164432627930411501721786357915027087925226,334986226650931676194527776991533080555,567673634967783553271722860417410607941485407385572861815261061728928198302830389468497346740394209624233671944937461,11513786135539200608071865419946378509607409603111958420993074719660976558859733750687150043223625134541964448176346338788400243245752629648183894015]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 459993457801037357831326236492004419202398528810856905408931500160758203267381698598129203053563517844102652012529139557151955420403330535655441424109727771225465156799568219272596511280805351003259875659093520467174998257201467165499281943127351178462206618224735247069366086899297045148411582252262612505926556898535931946775861688284309105361229743934107249397716030233521244176358657186054131381287788567003809183094521484700589289665273718854885800857695128890128434176107280129013375938168603972881500152013406973474294726648148727756366656382365171896341804397049683056539498246926264574865843664362006775146651808237033122331679353651175716917461010573400652584969779698636927253912246136441701719457192454860659641567855395034722246108957479460605365438285343793248221918535510832970351460799180097643249544209549085206567275563877128921840906766867787121386096542440009152993624319994159166683639063463115049894300649889622670290708434874465766088184754279125558041777468933147168091916477340596780447700257149452069092002456879541500065798649647172096398981639143230467569373159268324701897923448771310554792820585395269485335702034749132478305990404714548640449892217493716734180168327683237831577702166982867768419051945226504867977299882665787384881530068144366469659017826646391162551681129253542743565889825344956092132916548487817281659630079286819484785793300866539974772789254316763816996472184986735503336425295234567292616813488648681910199746087984183674105589899256583487075491189660055034037131605709454745913321418068640860486110905872426855738357020956066547848100838211116015206260858247958840057809330971946110312294686546696275834284355560876580851986770022799241157332617672173692157646223785899282720866507913126451305045962839154295737334766130563725149348341326167191830270005331719751377025405849016347234158771186639381826989656368922475449075380178367312919802528688434882370709172133908810654121341292037633920830657108838972561270887542673020902515753953884425043674493943588095888558060320260403551928239249813334385485464123213545446901084502385559586315445354347907558225899140345047098327799276206134039374892022723248622832376670313289077333251942770304903010130787652263137335015376976841645311426446515878628302913720205023224332465728759457008392744842151171480401962406375354282330753999862321865012251880982758860700832776599657392879291992168810260122155136142181110481535186108180468261326025353119974558226639034276601837973707904941532573220372512167526670560356437373679176285182876926662058662262501632040415461611426845118432069155716304008349810310464181144273885153536109140391611261587016681674469817591119559440004739044331020607015303153702017158762145981368351455765544933838112892686317759505878596843952894968760748722585588615611049)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [33103358707245695955364507380621501,3169280052597579674625787306175,32845135913176134887349035952115235355463760888776050941071032956742753602281701548227,1211771632513133256206740811615162636442931013569943043942429183663467876106012836372514559530488714141893,29858083932583091850219831359348935,314022468434755031401639914372039777355604508007606300364877266855443722453944355723114143244165545706499716484800714,314022468434755031401639914372040141650485962598936516806636054508574874520882352110880354550144084010091834243129547,314022468434755031401639914368558878995617456103848841069608308627871681465300918088797106711891967531004100614398156,312758719854168261449276073765377023887833697407881976124914934387315263629719961151541539722520474277980955851018295222055575757,38332820853851932243760096227610658686685663781964968186490140834241182585378242088119367712847782762340082098382,37848026685303149803214395532999202656748848972610710516235257275072405983773469988734540207592127682817230005217514418708687,314022468434755031128233573774163651140976652765175028673032590849703450480707421402641210142848520489684888600027344,314022468434755031401639914372040080897618918277773631530800208030272885330012957619914338839854567410294279798628561,38332820853851932544145497359868181336630094463093069700022582264595573117398555255677394078613476500131857670355,3654440103137982580195047088349,2373971310124390039708249346692825772105952,10000865737349224923879386087177148045105038492752956341925377814225559031457971267109607928863346548731715810,4679299420636222197724621121534503328926158921956904601387215937421129901981318855008544532799720139459240167,34401264525765547826800286557708522,3149775534307570989229679856384186677418464223150974127878193462697576763584061693,190364379786527528689797573576860951731489330012414,36348603708474949729382141777060097,3327632183597065894586863155517287414412456204406310672935691396131447681066639618,2297891166231496493352251138307,373563096099580832366305542,3654484834721473890382210244871,850780496270947030184693009000118460968403774504092543313112047888,26611551468874179039356176816120082,345265403481905804433516766040874218834758409760042147024202172425770425206981918318265994610162179335036177519745847796849615128,289791500822561956476607513468725764381,5620457525548188950950143414262557164762898720,291120890849837898483242070461631897889,350926332983410195683655685715863609635,4061290860783724079604030772972221157221305784464220652078844993293442445125001509,54839973182317127546740288025578316483946250074328062901723446,334986226650931677965469249056102162743,18057492946359418140036187291257551908673123365305457012400561587413983457929855651080178863874360,114098479427,33103031854804450847416890883318089,10973001218376330307931859488128559976902500683,4437085405367838472087873823053,279013818114105099019368511695065299489897729673216696593001668990329221487044256408707406,34401264525765105032823350836502863,29938936276057447151195979118977360,384494083777779661770342917919636894182924123804331253732382891330444641870161,343615416985061271416071563395457950035,5437253912680417963442908176733,157130338400839574731567072427987345139819391394142,49585583558322320362825009473726303321880875401791713233433537621855215970,36348613619248819002176310619414884,2703769857682865580741826781542,3495983778109453905007959187815,5620392201970728390627142632929494509331521898,134831242885678232119109218639988153082404250165614,285800814840509416315214717268281205103,87700089654342960473470415625929112378066974286193,16713943590071195630857140886217074,3496080504130026627123612033400,25111423198109535113332885581654124277511383157483258131882366,3773379072929951808701015859588,4496472679249391230081975820678,3654602100525976513811545432455,4199311454657918706149969076616,3169277632975053034082530238857,16458891953818143569227199541014163447219331467,251166266672550398993835976663194941413707163922964869274224633257825652175442093316415884,108524213413721982187621044777931011887330633032077,244597423605431251003613880717079519630,244597423605431251003487779927513932175,718439136589249073916065309387883592730574894490263952,134831242885678234715287371766824106241137418805649,134831242885678234715287371766824106256533265949074,117293223237729331958773604886131622821760853975443,150108592576143728563546472014952373199328102295417814179743900038035663525885279787932060697947971988,1481023850745505210664221135494759848354199,169496772654139063991693975364025590168,1219691643706588112381437673259745670078874,2057533666328840067304292445755299488869248732315036955995180098889215051348799502086034596253,134470283546630348015702813885984749691067263656350,1508714005135660851992051983440464031559621441427513760,1101598100833398757870815965617958307325277028198359458,46278316023663487127580860974780182004016521338949430911287259207690868337834490721294716733761328233975464523810347533541795,149841293847925596900392612494372080179661850092282195965000605713737744841785089184962100934410150308,6369135378870739373596758464248178713949278844591309111652587350175849467475683611421411538788586422457798319224097976457931929924471222351467487654,45168465896376359538866765721869007032312165659602665838129522118623666599,2060145019191591904061881328040,120214932720676612009659832632296538922672124436905,2009110178921453277723011679075405555900842,134831242885694185532336713775259506036535510278571,16458891969774072380047696784657834114497487276,1104537541719606767883174048556956258706620782901043629,18323802804705044990663675112660850891997298250163811782265338182670926957777558294948853696602542,13144250228509732085025277803941118475626628276869793128879,35038538817944593257659794580946689646405931722163163912581562903175919936941252210786252149092118255951808940859124189602225,38332820853851932243760096227549950278374751178244265182613467206520337018884917324894222183682751824766242496947,2384853701186640497259070895786671510069684,348930787247542048227791371861170954677,3496030927544584448852860445111,285804709508811731431063030512051757496,980554908393378670689491460539,20690355645787014686121191260037566,1388506263144673708537363877336868237779394,571202995511827818170477620450844621975800800115221985687894870323224246461947941784374701487164205998531,18324491325849531900335565336216987871109924973674919807994715176035011979695681609795717777760710,44217762622761249341396332803432904,282480259840127418054408643319870988748,20689969393986467130371974276325838,372869143173314688183540288100045857232,18823977806930198898093036393472466,370205900027974678770231356408006353363,30830500677841897104213321788596692,364888988044835015278616128166884975061,122767958516356079023111780856816877200982594485501386973473428721665125871601010271151803619131269593,23853094228247181346479912962335194,314022468434755031128233573770682388486108146270087352936004844969000257425125987380557962304596404010597154971296220,233962301564917944548541147568424264157,66263839466624786080222,233962301564917944991317063940373488096,15578673360393458889242213577302498,36429148956981105958248067685851620,552897732264013888379534041494900971907340307008844390070986062714797576897864566889480602287862112756087081205834214,289788985546274739647263435732494721512,21073691127132568962513332240993855886216879737494513777906399545563336134803016226497066678274081528316320042832556408250858,289791501119667565757524818067067642348,36347989618888102827630134586548718,1039012195988130814329397292229790546536612922698485948018097353107408920199002750065720074735,25962752021862662169265993107382768,25962752094399687247816819125559793,30830500677841159234443774994194931,36348603708474949819454132448698868,285804709479109633116561196507926569461,285804709201811064316636008327815832054,5497681926989392494726112557451802646454614943137478202426459080054850007371071352350823820987121845300686527205420376567,35537307324328882912408855878771193,5051103673118555361937637220859,1306799941954361012744251547973658212737532,1306839158155707803202333386451034018587134,40561086342855937400281133797613910971140672692735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 298247017039831684414979191144706571622026864281337870007482804396098572140298103012165391809580164222092997432358872087213049619404388141602962128990480770231900659939490573484586702093041817374408597291218617625687548661676426863158027727512438495486616302047151632907245513613245431810720045150853173699057662334190409342422107309358310508743077374504628858780724324434544857506766449797503730022482878858500551530338474980945728767847447312147251702596148356446753015868810496614319507295348146490023412056018798713829356403337759353603116309813172044145569301031307678321013659494340147243601631327742511340855797234388714552747330956100033073822498013460740157812023059809388468740182045607573906544855065582763418563286985798291715337664044138830763134075403045684229734480563201275053225295987570861398884843128264012425057277145654604583262124514548336553817080882860930093083714650693097919895609125019333011220475645350717712983505002974233176974232798470144353219412943368332226084762143738124309788779542898799343557847086484251221143326129203016191415725126510030874233923357506795459641666147332220542017599141057316125636063144443123329017999987166176282424727101938635986840070398006189004782980600627643475407833558839970821183824489226829351413351866135344110561854758576993122914093114023827804383890111280997923820600988929791292130058004928685890472974122690833785386835278747543733270673392790707218807201508796075763586351563920668988312943514074293029574686433579705558290213477098048842954139873503770247595800938793463003504098113249760559850241551820230617616141637404104088335324268103437820025669434819488790176851025189938667065830809697635247243839781715939196832429992087338529179040094256524702392256030623960486997268107955263625500271362270322900432807012120026590467312335143379184536414081102517143730492315705557561885316981575948357739637340263492609989211064808374947414457279621934141452788195737103340757628179426565660694974897201067703672945110643774359730419521182897185310738626914600461720414931195109895634001683842222903692012252287324062720032123338931730202177609098381171761631904746420041114105594863326128330744426395990164339543138990393655018392210454919599890326951467705327561456370830527268068340404600872542808191286679864856368632050019086203348542431115381629703051832243898497417649247962223875510129450684926491093773159208784979747276910178815952029830092637534316312217107872315159426734175000286799112249950135966040615214859910940920831640076865040757794502312707853146187234211439301031084340214083563716768625469826121804965601879135734565791381730210092120067788398506551639352459339133336412776201023226445098032734836440557385743137672896825676469082520750796517754379226799242783933566980471362052938599690405140542906626471221052775081129481843548160027520375308786843501855444081412278065723280235128234202211594757711981376678634347369142670350127674133016600208935576779208294131744805466843372029077549892029542005694915163561443671714054624679319888637010514558606053737904177608225411025664317005423194778751066719905821503766087531967550558965390555966757532731016265466322119370249325744840145364533631455496009112881880457387335867233453915259710841778441931716073651986290077359826095548895323335541384057142775397669285888999574162135411262657091711958556512546927693000772722690833129791474002941676351242516218698961552839387055524251065616979500391216532868534668926342720103002765927147621365890762311332050633776)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [221989594839153000224405013036727214606,25962722369331634527283676212896307,353584626953448140462850116347560534580,334986226650931676194563805780498981429,233962301535226727747097546726480323126,1039013191181097849940999394718147020311499597484813327935939047268477928841596587734219694723,204715715527662235232439632857025094276,371650874001753928632502449968427807698416976861482603828998294469033632677628341866776998687898627961528180823475738702443520646,18323802804705044983252981401337813004642300328938093637457295664102158691128341604361482710459015,2373975297808347677849115158994580443406985,281816538674303064078691374547804267146,291121621422635216531779983057375404684,45367538330292227616272271724661597619435666120786450662719501912354600342004168222077135148959403426416305046393758310539918,4680641926500956573780294381963751630152661800167532230966971247818364595213525813168370623672368884831898612787975398034,674797688934109308442522321811187300553400652392526527220779835110641504442484548095785537200345055354295713488511636,52175932043621668666973699808223255587169097850126861386928478964842469509558074731747691397083720076520971650234698809030531123769222356122629933474458,3763492480381030438511077401245,69726928154908817161541611385736642074165308579697536079976582951816866758030635530007479258166239902,233962301564917944548541147577282634399,3248480404210452950499029426849,334986226650931677818183599426451022499,4437086614293820216304707609254,69726928163064919210263380497733608485049081138592795867233713519853678007737260713184847983183045287,8624598586899451919781008366078863050687186081747095738187102973767652905832017839641934448732402814325007016,2003742097826526539296757658781228700443305,157130338433474777887761520900474791404150870942379,33103358709663842742498945082860204,2384868321396153479194634822201594236052141,334985658654310536871517881755730977454,34400779250852296318503275804762800,285804709508811731578673014105018147505,13070103765463135331502226614322835946057890073998031692468,287048352732352875816311932576598736889423299776460557442129453190297508336321354888461101601923403426315163665554691208898159292,25962603507745049944881226211435206,26611551472500956498200073198609096,34059303969006970095137757775276504860165527298564419361013944872559326961154339021514,40891804034950016671849786357064396,289791500535351403258168309819045749454,1003521582135027772663402089397748283572495597481967689646719893451090172254243345743562248823890202075858,200727545634010967032489831789606675156,2727403084963267907851668598932464367544792316678804152343923607802358869518295767,334985658624599976076242709947388535512,2727403084963267907851668598947437086756048516464561490742216651253949970253980382,36348603708481443163462066356265696,58861759635148802806123765577677272310071588816921656580005631363255476967,34401432941222658986463332766327528,22068687892321207279888501615796970,334986145461851585454096897308658246379,297767842768886324823052404841415877356,36348613544294089822331009730650862,343615579333458902830439810956124037871,362783067045782875128423358230507911389651287833987415453174608851381880529649,941986671073048572063879070445656477573876,1306769369710457959676665859117452083864312,371650874001753928632502449968427807698416977165024618239268326997174808991930792208844586602270721236380707922401696367862424313,265862394705648344612942549387177665274,1104537541719606767883174048556956258706620782095737595,23059683850207973569515581323721240921856123646,30830530399281401442425111318012674,889013913544596321425951756139522591262465563714200329,108522206243236856291873284788972241132281653699344,24096740666456999769035195000890131,151207858303750871289735199630658297293753610798716625135114012507632975037588433342810275405983294231,5449923915134968044179806128252781055002645011100078073737807831030319658517354307715250163434447730603303795,2971918885239053313052044150666225716469475913498887664786507929605837471314518906,197400662076227416013840048739786498939,2996127357592699798496940859492403454265816527556471708199916355438662696758877752436260548668614827387572786727202431878,2996127357592699798496940859492403454144370070875335447118734946180162179012480780403417167391429481077630210006835110897,252563705030939839641123597313348871159,1121988922858965212539890181791426269082162686068627583781011260259855467449893445449725285454015738444017035470103174653057157972346440775738367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 84899758997734351544840221453905907075867607883589116013547187267111792591127026714204264548959667839810497615949582646888788532184878842287317985231240576269930805162583696614367666884255318223803990788403634244198869427471599717251991368476625879240826905174638099209734421581613889010809515571173576383812662582995514621441485033947366675952143185884277815360419892979833863523316431628565165690711343612803052825612921644412379522884294933291912502074562468081562099812155094107911034756915793923955074963447863070818782292813067490128011254349567435295926633482912072384081011003159940243579979863020666894853098656395745894794506759282205177770795709035020534112876663597809307270481704790259502671386617240524425885137921595902208966531171335393326286830386315752275097260775582077240039471792843227814512285348690188635161300271900936303463124540024139628414349957376981705598129013838854820076339071328335066468958338649585376720629832539294452541401087629860584499185549995303257297158575385232823960396652541553095100830173047967737673142203234446147521139987368652750028802171642055099121221101833703693034404965412620170780497849272331891084422243979454308772517071512805315979040504137493430867497414168800510047057645847968632551030980060696690585981673952529303755992413034492422766889593577280695923623828723854344148014203105157654783052954209021110145847551191187298322828205660490951944579285307963431472012423192137189425256184646771307724027625547649218136008487301786952384473601580038896640652437749651808432118331957664775619089353773117232769656870323972282088812473323947313996769607919589624220960033348787224685992658708212048754000787821353949517962891990780578869837653500887411461140250002469690144983500359768392002076835245743274553675564818764613789951807948999812648518249934827898081930284067566022342226058128601520485601964240722008795409521295674101779188001591590852186211248170071509753968599072241739945666094682942169087921203935489363311859460818908456043047192407012299053055147008005016358757859996604058987796755708268665518668660383755200907618126352970223024994974361414571360660778684734936802924173468489027235209109744027903904580393364641839419435552030899135129752235000447684436442129317778242958735259876602748910821177270385812256078363418710784906425755447028883145298121126285653699840217503990764792914778170997162256712596020435992999093940478724082423610408658725366496753714183020349780095561715937460082646679109873861267179490951047174866302169221900862910569056775780752497628306316537269068239870595130565126804072016377887372646118660967442161495177328708116984300053013342742552758828056057769294201406060475531895974675458757995592902779087953510596023670542616377300387760761132359641808853145114303898774984626065684955467975712480618384991102706346871249699704974054730375644024433871305586678664483640728334968726633304491848390211399668092344730054215734434235885230959408197713127701278285248174881703681664580882623235489824601386899743218452830667505659958076)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11107034378591728606936492443453446292455040126,244597423605431250855913840532782490839,82372764762464515190737588111292055682543649694590535210812722084206599511544855812497564147484448958138110518488,1655299685651887890159782656728240904864029639753344231,34401264525765547826800286557709544,1731607412427768755703195935276121014802558814129003127004015807071985041939211251782995420395,334986226650931676194527796782742381804,289791501119667565757524826864502842605,2674044787859239593324167931118,353595011656118440685056017081438381295,2572472061417513197083709911355518686197070706328074658583709102238233870633453481439665926310444082016858191103717909744,314022468434755028940882557538515464623665857706063801096644177519315658036310239433309540987365731195447695531681009,2572472061417513197083709911355518686197070706328074658583709102238233870633453437881528793888379165525976819493366768882,38332820853851932243760077824525813552693586145759741344805182484579883427881002180932583927983764997757716243699,4679299420636222197724618875064186224694041277558562175879538877512192801254761760124377946202357954221548788,314022468434755028940882557538515464623665857706063801096644177519315658036310245415484598744512047307158463130477813,2572472061417513197083709911355518686197070706328074658583709102238233870633453475995148055575428666602864472195426526454,314022468434755028940882557538515464623665857706063801096644177519315658036310234116397557847702239580219453604996343,1674865130926685642725723463107479440441864562236849877542038249807698075893128159206868199206261264409373687381290648301395557590264,314022468434755028940882557538515464623665857706063801096644054913678405041195730665565543733551078625154488489583867,314022468434755028940882557538515464623665857706063801096644177519315658036310238768695543092489943104314909458015484,1774681239915034977670546373736630179758481186135934102843499906845405445299473780090836559982739415631529236136937152236855167657214,2040869038543486074143749829105976951205808090703330154587944041446768846204277327623656557531568798562309135718194295535142216770815,16718799163748237919385598600036163184277979879041680626384437587531930396333364805860850311015674552622622303454900155638012658195735808,26611551483382321892399853842048260,265859879706664532434231938141869581574,25962752094399687247810222055793927,4199393669582826097960979571977,34400789156790314666822140180997387,169495880129076463734144585420824388877,38332820853851932243760077824525813552693586145759741344805182484579883427886984355990343492741937868725830133007,38332820853851932243760082798365409911349936390376331086830909918162903706023066847233528564331053684961453385073,6253327187192516599738058422035111599930139523605093426551,36348603708474949729399737456829817,25962603507745049890820435007546747,233962301535226727746971428355734250876,244597423575720689470342842971766302084,2955838529610502107850950816181583837422403380245849823833375973501943981853221448187803088931567257386549661917357769131838469678478,271180036964453118732862966391112770960,233962301564951798161055375509894243730,25962752060549764136460023461881235,2923872924840597328651607569360796778833300,40891863459700450770427728895452565,1305154585060237022967179129531308917505660347863672216,4679299420636222197724618875064186224694216527085327807057248377989448015982440278319278668481545612468266395,3169277632975053031883506984349,4679299420636222197724618875064191652669376750532053003781870972137642518272642476032185626407032933075494375,25962603507745049926866827702445545,315254382392009685630476080893893740563907326037318899783346352360313849246856357918504247467912607232690210388157938,1306839155721818650764132935539980199536116,36195386763327528397587992011411245936618848647093752399205620580771439679917658522668934650472708759605754427711798174459391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10284960811785373731673817490641703748978604337947574299000143519581675112474265027941441680948955540925820897913753725861165111982461559596002531412488141219477785083892611877035297104949247929857835805649475334087957930326324752220867892419270655306540167250392493860299180819255287900369436218872068716988447793599345614064173515814995625036012561975972511654451273592625232993307376401938367173435614053609688082487481509015822210757168768069198339943484017154504223358416235364255337433315868408888047845069857519653125367712398826177987639836872198764385131678780421527819948239992543443118585508889397659586514820407314324818019170492211139479610983165688579749718770429757625048577616809160861173158490447410189624444053351164802318939681422286461070063461917791185948756080228250937827156158936936532436562732276138224170088020037322161179345981238707335949976874730623510013853715441670519883843016297057172162520198594697028881876557040249584540839071577774707465417179793742598658598873780458461358275299891059837040066127043355835952908359805084502674461110565519099204111661829246163468540648306061237637147494819392900367149527649408980508566244930777337542302107039125610898374436321332856435798087066218143923585008916016342008999139285206633945142340477693671660415459432318680996130927840810310924973403120727513950045474139367741160151839166217170907972997200480482218544214215277805424682427247975543495348328086668936238989701853477898879264715731793595034086407442189612694969977234954481988572514339280462920332890318703938789065831787116026669157900669696739103040967814002966402452397914022047369026586589957547015955868207505578642667052864242977346729510461816833044576289789137643792384931077677634399949895137792475658390741187346397837030305313523574907617776281862051492144018705141247919488775274231836727722613608870011056704599164588743020173655095069373068045396053977374080369403509232139364406835045701187885568293964292316988474261422078497985758064953570558910157463604552766272403426759224019792382270905856102706638348844719136820375765050726407263701653223173810036882677528583464408210427011603993984371557387645870752227990389967102091802042046904336941243839459255613330395483179655581746701840856958379218605985034181490576970762636014404903092951764937454691007021464287027636874121169987487359246683098079257838588212902300143509306189335409989887444529521389811345107226411342865980141797508207251040358850303443011574293664937271830681065884768689268479813020958351611109970385896301497257948056052886629676476175360213818765547681613800411398440705493603399451504480703623658898444298415419278448468912598345399160400520534968474462593744028317257691297269041738260111209650014034374069528460751083146956558619188142229163888256722402186846887157120093836578397479376150348292084163443008222961482964915656608076941867311144335132325021405219596948463232028429873356115304678634906052788782076958141793295474426250127558487883200055700656068)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [233962301535207383162880075824964314737,3169263123504034410500541163122,571203542558132592495681015022483670006618228403970679572418014891290041013481479285988178047417125545616,2285765245982019353123123971488713005943278293954380467218232098510176370643432578909744834198,289791906470754029510015992413751486104,40891873363220765035453339414570649,4446917597287732660918953354906,4679299420636222197724618875064186224694041277558562175879538877512192801255005149039621766247429924584531612,542829093806449887855224490,34400779250852296318503267751667371,223313615636208995098262308683306625180384709555624383322416634428247732756585060638664374,360836163656687777439293133132195422000153704134439396293534571176079073886838840598834989665100357885732170836011119645149996732,8238818232178895002298564337162448634591805465415882531602726782169879589586591951688156920123786232481785577,303968162885537851465855666843369361941019477341243138154638445641206019360797729300499087138642783147358188339935711697188267823,198371779463477353410589144185994706319111473928400952677825880908661427408473376567401352538316499378947077906926175590936603275801443542881,37104338720414120129384529918548952467342428357425254293835521152927291674434956211998137198111961904000892099406178661017452,2955969862095674178162055375963370596123769797713498126930122463770525926420787385894818319105696575053087555106978278208230268184498,40891863459698679865002054337177523,3327632183376088678566130084984260948436572102150505291630604822673823561986516921,4446988934242293590981405943742,194765119809819445429631782065882357527281659914177,285800814840509416315214717269086513090,4199313872509557935408318425030,37104338720414120129373330373250642361218947086884529500153419872891695915790235928398855827239831174196961815257579207632847,194765119809817451587638104692072875713702649767892,26611551472500956390102677898504150,44285042363987167374075116971497547774398423711164856359068719017977358297,571203542558132592495681015022483670006618228403970679572418014891290041419159415771510824461644375107546,362783067045782875128423358235623256404965321390843118852098975215024606717915,4035079456979229426366314588914101342246680517780271531395673188892906660832454764020870808483880964138995765787737827292,2743954517935775131538355002810738631939936082499552703962774789446050812853411827018775412130614733624506174227056011229,4035079456979229426366314588914101342246747218547021715514768503211266431698960583925172082426807793244709306314489178078,2743954517935775131538355002810738631939936082499552703962774789446050812853411827018775412199941794414158600210011498463,60127369418430766856168427898139167881243298804612279023648863826499505421975896766416981912909263866573187295200,40888108580347525053297802847783843158780576027923117637079578480810684157211086224094382979036744128660462741473,22478475410929869877562204183025570872851956387836335750863051075142048258895149686937810170908435410873023335429555057960930,33055370911573847460792849112384318197177565757178090036191363297548576495987703911570520060759789553660641353422230238898147,33055370911573847460792849112384318197177565720122811014148490661313141408049780889207437992849229325233064237535641722791908,33055370911573847460792849112384318197177565757178090036218329826233956420606539546534269920835446629026644460222787243583461,22478475410929869877562204183025570872851956387836335750863051075142048258895149686937810170908435404827065999725508058785766,22478475410929869877562204183025570872851956387836335750863051075142048258895149686937810170908435410873023335433954178213863,22478475410929869877562204183025570872851956387836335750863051075142048258895149820758631531216694835753246398055459061868520,33055370911573847460792849111549919741274532617915221273035163859412095658589510147668957874825483304040869915065570847467497,4035079456979229426366314588914101342246747218547021715526287035112514873994045368203073535961686944304144365357929441258,33055370911573847460792849112384415978385692534074980817366209603200382890971985700606313227643066306206849227649959994697707,4035079456979229426366314588910027270294078246374484824149468278790411937206713495701801255062978181704617691945562646508,334955385490206925236615600929045243156730478820746179682955906914801124615873218347781185364269007902001905199589357,334955385490206925236615600929045243156730478820746179682955906914804778459283863270598553050091897866521835678574574,3307908781126934531351048038383,169495393450277552311563808026006038512,28559851265248772581945684221503473,289791906470745566143690815281185597426,159517501818215266189979774837851170803,35121170814043374332517584449986825477849457168338359627630732151919229024967332191402481838215661623147974864488567943571444,28559851261624356414445015739443189,289791419692917496797961727574533384182,30493779032511634139854177292922919730771363168778245534689417717844218477635424755068244633855432622568472004700702096074743,4529338222706801773606509999822874650145241726478359446547095893394456740359694950672467131876473032746802974622899873784,45191318283739038639238790670100473,45191149905758627779569257373935610,216635893544315793172674117887772238740048972916984143413513172222339531896908420421244697263517751643670370854969655432608589819,285804709201811064169026026941120456700,8511587910530385645784104064664747129522592912425878089540596135199302758005271760588160082814973,35537307283223929161876976973850622,33103031852387927499872723498969087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 117619450893618571375476016393897356285562192395341985452507759376617977662210458772527680880864972314260989738001642090520329626003758141004522197702304833920329360768475335001890626965879214553326459273597149681595901375319586701731509347650456610416391925932763089206794807750370157223638450654221646595550138430669627721982096851331651419366552945745634866704398547820276041969476949436815426787657821257861452998104567735241500352288623386669370789387223581587384945574005849936124866484380857628454711880271422736216053862042677629153379753840229353258628465521955415981993642235716007374858998503400594555846516124735455666740136698186557870796688709992040366937532950158469077157078789280143153937450497103620833941344712387029628813773347455923579713955493024676652958644837529793828062093801339513696378341460746425362741713815489469902997847323655098426059532410216068268574311278479301665367563150067346543212149758649314334964622890202215870470730635088256046361266914771345629411651619180522077035929293383978763248820585853742111283705376197304703985297138651812147526378845154014999089478649066429908605884347715488926078146768021214099059343123908360959546223458616369624485877510388934587959071306764678920845831235146592567874811007220899924249658508791361093554751374197496379369924487535992915206628585286457787853073776412563591545829385109293864997503159045019204346392124413567819054028224019170434252678807702782049397811312826504330356677707711956836603082616686484098001438321497284125412017985674534380086949652510700729525214713312020035546860657003374762297905250579837323385695779024096902875098839380014163772703091079978483662897666005534847250042052035119144452701631463598838802846903082013003161054086378795356118445596628254531190992015512926460631413690203804994337495423624802944696355306029148951003673636573353167440201667277659375349871370069661141772444613983897582863986455301056637170667038271743409278940831387493205316072026802867584974851810364995520578390349116335570765240152129658172510935184752831916285935896809721799923717293715950512369483836272404000413973855001235492967624976885176403195353742751469077189375837218160503013507383446547792455854438042853596641644369882170946688643995421507311756925156312264204473964527929495395061282199824700859740194188854913626579537506350068839775834829857173497250444490408305515957905664759013147981085387617260384405935848954170043973031567513088272859940232226771626098676022927092658506280670449218321398013165786639700737931126148013428262786982227226665251437454730115711220903399203584557159299041418101579112777377136615481618811331328649912973939043391513639021359601490898747336030270316525226892511662245430241499219789086100258343481498077550375946139989565675745248054198190899978497716019078779566456858967538824674332815659333037712369861560809605168337647255936013265512259181126207219828740731972001781455013734293694302983629432992849127847128139029578366476230166806275384638273530384362202472652392330879945297184437834352408)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [23775039039284356873345824951795938660859357186,8511587909534767719914747483610429940694007394982609384762766473123669626661414276917979084400644,13720589426028859495869637892498144480343216361310843477949862757561874396346238096937191006165886811025479004417862614772640956220024838,12357672544497145865429144469986460829520553847728045344055348242241630185782285122442111187591282039589351304580953711402443369808504843,6369132329543660725948937964871002879293102764908064134101723077008429666169888890111464704072112830960070299411116282281420292187743515715569821708,35040082120648544411170890207104337999197180148493720390884943016393738810586102802433089785934782580497343376433586560051214,29858083932583091850206636682815504,5516497791230301218431796684817,33055370911573847460792849111549915667203126361624266244487854130047945437077096860113839527344991913210220937529097613060114,24665887440023892431661250364803325310452377620,2351494690212958613880894134919931881546805397621916350671536267086466449430514631157578310798846532496184365601946416556025313339413,30411318518869371326919642524510278570738555352439435639797807357412112447683175141363422661565096880004706375246913189554198,184143670566337494036989576667345476590403226729155262471070114407564663722237470514666088758855557261267884616462788903445833751,23775039039284600272164594103926704248161675294,1220808805828762808090745342325282498109026214150965669194642946603470413657042603049566659157256576608288,33055370911573847460792849112384318197177565757178090036191361652044019174781661756601337503409284570924775719842366890289199,27259962846216918346903186055820970640184847113672690461024699120398708361597182290064,2572472061417513217242234178535755327016963054543698722591203694520082498433661453157734168399716895572952041348271286452,33816470357478753961272825036923564996835226405567288654887748010637104019601782712682,22478475410929869877562204183359359596886429282069032503433301588495182851450425655574266363353179372715742969227128271382892,5416986618299176601299365083204481392476545594607928605916387013990080577831782594897119234862007410696827817089470409071,238974296841675873828457239976815637717930424752944603923416024082804977670542081705972279591167293361134832292905594795428260209,1005715116232775268835273966920682954146466310101515283367384561597559213965717827416409634582512298731905,3722385135804642839337668126577504849947676168063750675621266811260280575883230577256964197739181189324328189154620975491,34401432943640362997688000956508548,5648985630783547303863797723150342842491919800584411467681862295874304398526621553611855354171363043363260478024822892933,334986145461866095073103765063622994310,25962752094399687247799226938993035,406205100509776448412262501560585549516785879920997056768004797996055873890700,454392716773027690348836441232605572503378438484344564895174171296420968735745918081227372331559439706685100932573585,281816538684193284142797183596667251102,3327632183376088678566130084984259852131861917805004330626646017010933839588403615,238974296841675873828457239976815637717930424752944603923416024082804977670542081705972279591167293361134832292905614586637560232,8239071324428453242833848777067281882947386330487600935515859213841306980035789860840765576259653610774833613,552914716997368946403695732176774538747217739314229396084798981018463561787797597553338075672665730298293542092646876,8239071324428453242833848777067281882947386330490413224218871777093857849989403209794222970466172032180660708,8239071324428453242833848777067281882947386330487600935515859213841306980035789860838347134324613993719769592,738895829595285699612412403611218697210831266366854740823065504255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3104648939390876705518475941478850308150165656345445762088172454617536618983319695138079673861706516408622607520131947246139628418217939449709113493140730305956933334823537419890360184552167520641107984246425519383940337486182823437460388471605693602424269518563691212566524043808390695353794665685285734697810254353232644908654911629228813407537423223189906877274480739833200326097369965604323942469976136729687392720718619994004366857512958104611591152266540545143306788356271102895170608702453400329392685726929028452897146618354140776307753125072796558478057643169805270417521993620469129181536240902811164625162159286967191024396253058607879460166976251399431416811961479276579868741316958376354863246211852299345022450219603422872849188169799194800949434281017802945683505574935396745016091217661833781652960580558205582962582583175389858358176220253255491668904036559340984390206517447494188319359106022277200663110222281649769673661971816848147288772264101706598034145064156088006016720749938133407484606284324235259256633330938960445097809606248666290431917377303995256045941162978413847452949159276566416927088825113175842692008676656877698569270601257274680825598989380946463725068608248161369870573599924361303880309757586485833435105118861416738031529584369485744701303540216791313660268290102777551285110353725819045071436354982023328140397640571733136455693677384817027611639089038119658913762197695958291359616303232269720638803788183654791218186875869000560340067861453775719370849829001039599835569324456748301745845847718097004745439092637041804349597321853429386109970417710139253605345584587290052526125134942173968890461146797239332391201521601468938838158920204322479135288788231065708101261403142754980037817494111716778788913529422425388097805034688709037434855453700447304161086278310872788558333819217521189112317163981980933712754658844758828982539967584477452466583553926973114706067452011117494281995142382061572009898995925162730461997777178669652737724416207610025839863744746211426469900226429734947813142638697822877811357253276859518625192040709737206199407445201118495144965403197821684406079449307624342181317004418072783420571408109654385173910778717304682102643458759501041863149271055163712666944397576782385991639064024159478654787429118920157291658110040740426599007374006653295124514602765355407345478901388477530903672213116927614519370687655827226410417700576471223564703460135991645160043737270917984697291018194447672433454799073927965270956384795285270490106405160892066064749098472251505396485069596447903899178310593450773203752792067738018983246216437555283260407212439679698718474121257276231024738054269651393924892553632482468160627116926720272162979923794606068597932389792460707884893351848504238010631967972592562762365813576533555982766484298624614283832530159094231009952827855519251178577259325928675560117905473639928302439946050580331074238732018071919341090434771323951162853811162216297581533121447918535550859121690)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1005746011282770171244366305794345932976975870420849723573713282939612668461400129496868420554299961092640,1005715116232775268835273966911635592652742680411145662767001880658076267518023287415309486208819012938476,1005715116232775268835273966911635592652742680411145662767001880658076267518023287415309486224212444162845,200602206654577909654486920763879804631205060291564,1673838941598618071678014420972668085643763941540679993941656623161153492262153052882950342161048061316584203622467957011852599549688638276217855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 331362301550698187148790917270002115539223484306091649818781085280051761326037744138397016915673057391225365461961127286908943469092603917743370500069372571647908580923638697474885494094316617438563452239752165772615439507377029177080796564734734389384823869034259077335067235356809848637927221426394129221236747570017312797952395148938225001327591292473561218036057787707274747832336097688042536634831335183233520434186822865315988007546244664292233414825267417860994762156141193100838627702435589029546745379350299172419452429947657477201071574462381595105950490914110160464102411821807254210678790500590730909016424248960501606459354757310386621332823857836035880985774208472716662064736109352298224496146998394672679060221912602093606965852900407459366803038475652670078130552144896756178436516225221307619269283208479592045143198731471094233432101574843537698189614920221241693877636069307760842063411327941229586857335219839239513703973187245543626336088028311616488181155216920366248813172886142450839791030072193228795183225303321840848857751687445993778576730143839612073979246656616631803077169500742278406861792690854568319450899891160474805680599504821961874392281754849706684313378786963655000757419619007537793044595910575468644086286269602289456189333040624351959873865558964473643031923877932748429822388148512265238728067644275083972868878139345015801656013319382269629174780072791750864006295042880040692668521275061043825059260367825468011339148593155085266606650819519223330847880730808406681584450940163328449906730465149672793784518547044790721963926522596705324103963762751978460184515775388078025543034285246396333421609903561047377542866916064017067832374777008412038827810693001402573946648088643867065968230188828817966661836919021984839861377724438840665933537674490313134904939419894566598600443819261382990847812598785616728855355560966819701499031010785148263542497359919151731458178873145189754259154955962018596982659005313195354706409806477888679148009653733740040552989479105050328849961462837377826535906791311412881472805442914032395899564569668961521898079474443046956242377357775014753945424901820933141521276082473889407081346510056290791316453860216827235410298160825135761092290816930900590731662140234892176356416105656138382870608794355741046521667639283089213108991155806394872397945045946227677294296390428540149950538938564505362955676489486827006815794335064522049392080651805675864631385224807972346377199377723323815488596242703282090530626418832255048967817740627523644901583847177924143206816277872710131781453416343872742705770100152613521322630373973432370038397821996621151859396881740497377501617586991241929916724907563586591788050865113255552615298851540712)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [999834466600109036274167881748483986135981596124228632,22392612131991309025996221364415513,151211763155050914203479578029714901989477260690628335434992111068088309971712959033968247273954913308,279013818114105099903196461386823698624518753859230641771857899394915160059511644421008418,24345959507878324848429600046554698402671995959834874745068955084232751161237159980081,28559851261624356414425221307575414,3307948675236133855555488001303,87771946927980509019033368530136074835592292085584780554175204557459827637568687305487935433355668945,38483200975587119827938974717278757257305813672583658366059438300683064981993396728472426722015000064341963812306,314022468434755028940882598286696600625579487067338423906162794520802882000481772356607081774971542021378154139069907,38483200975587119827938974717278720194790558926649840457617477416372055513344291269147396223833387215005696503252,4277166614963834361303246604710872364134425768639047575231892531386910763461221341839903883866579178282443212970686262741,38483200975587119827938974717278720202028337674812596551214015337407222846651939213596253306107385545386799246806,38332820853851932243760082798426177601592919121393480680012067002005169695922128612822428761349070244396402847191,38332820853851932243760082798669011213121135376578173420542885941337038442391984084346055213999009445013300030936,4679299420636222197724619482259400782962129014284885754259480714771785776630991268135356114742397236704030169,315254382392009685630476080883947518750866084293169998592426181188517963151527725867681540561956907063409429390142938,315254382392009685630476080883947518750866084293169998592426181188517963151527725867681540561956907063409429390142939,4679299420636222197724619482222345505044365557135140525161103729713746766955258143454190386452514523995811292,35038548909783731087796197552923420089885137092006239363667412883435300061295702036673403431176329103402262181168696803831261,38483200975587119827938974717278757257306034582386648998401915802204688020847136511233825019465910227324345888222,315254382392009685630476080883947700905717505300023343320414118055639565287606003080165642313471461591711928566263263,4679299420636222197724619482222345504823267031225222075518368464399618448593717749476941217274041296809471456,4679299420636222197724619482222340077069151435187845524914603924277135702846912813004552153391936204439662049,38332820853851932243760082798365454375513749605354973128762058458984454973807411669416259855117921320929180364258,620645332324038618968089108619209490190614577504170897536288548869402960733927369163379366293180906946326888167091683,571203542558132592495681089138469026657974421243622869365522905126856134662625992648238705861314576756196,4679299420636222197724619482259400782630602546826318284017789355661225051030233130603380760681323621936901605,315254382392009685630476080883947700868654988388736963220152136544666771178279329841366624244185139902749292808482278,571203542558132597469095808185534018573847790224581863934468624819880732886342328351038540844703013776871,38483200975587119827938974717278727614530968784837896596134077103243579109779168956302310508170631633062724742632,4679299420636222197724619482222345504823455754144508182683602208090707913215475382055892935542351541613735401,6369132329543660714852843652597157091596414977578139901093214132664294009162676183826159268867442607143959156066237340002679927414943923828015869419,11107034380588329374762305537416834061007859183,233962301564917945138746848550918663665,34401264526974473646414918148337139,38332820853851932243760082798365409911351482475935930477503815122827839318133300063439668703405662282287398628852,571203542558132592495681089138469026590571261959693583207780781928979850936360563597953013716036018613749,3258307754375563767938637999608,3258346440001791436072228597245,571203542558132592495681089138469026590571259147404880195217529378109897728689544206606374783515759848958,45435133121692589690420823156796927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 235749017432430977088078934468800563152377243649304842965317052008606061134493011027280171475120407361897649712105853825035204516336105814948730329437348699654721634964181571251671020210759644038146577353723102171673205129975288748892741575623853814226875560565814014015466733439930503354011661949148813360743222544153278865459995786329317651599516103374944879830648321761946353708490459442294908941418560573438281015708219832069535472559009708196389368597667060457992253788607206587826451233169413632288592945617492693792912543192742771961499412012142266672960761591773985398026924267375273159365203883312025818730404930433983113636380778050877252409617541703661345835077162173035907314548450977735981433633293090479124506855280658558328572193938209546926940326730177926466055174084391776119269165715635444034136058505095242873286025581889870026219113677928165029351918346082346490743142478030356358946350311085754840562354914786392720552941358152161781604170456054843526949405005359362089383966021201963384257141922764226319748254246964788089779291964338314790650046526973742768335473790514245876651475913100231136377631929087421957204439919028158581791303916465820500755899754544203741442558332846209488846362750324164332271360044662690267095105174763625942586165475452499705510594939367743785259826206744491029855914436227992531940310654073010751465613710357616908640459411122381582790373318420085721786852361889874163448888296157150861138646118055303708752268650040946942740943430143839577768027459690948356748421753809447066434077766011591005755552363885252195277330817217801494232028189576576040657623465786555810959765775895790132592432755152784026992618297249986053694425303316257230678184112998300422464860534880370023453075282771667587222585488562300083312734611837049034459682067535360513673587244721384080992227324291004974117300682999296204895098946228969400696883389125960243442300552108605859451386968573310282493032556180342765648025852582817182815232834459411144481687116688196524184422944750735828704772657703345348892133222700708235378878595923150808600770646794949440304435623076545757825401564192723238107938761429209164556456418878155271169150432330850063403091323897896299283347790538548634286133556612315062191932335808324280159461040999715328760118526489278520968413559322759107712288347259702353280881300799897183814972835344614050866798130549251853498278068129545770387658439326519152017471433965703566229716153841802506083713993121732794505575074903387032990400881563786716867469284769609265385848326163085972886174064515828899524384680602849869945023190124095175416766134322985138835752729934563113880915726975756897574333538527041819175407846539790969429104538562374868894163582157912933597063934732005653842873042878439073172360049581774364376151043433012446194937420645330340629905837464805252812450941181928157112934814347999211614954179202764996991095820188672714296222167447166294120218224681512613187146840903338530964251782092157901888584)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [389921837960778858430822813834807317384544641194861603938069569730047731216004,2572472061417513197083709911355518686197070706328074658583709102238233870633453481439001312312549205195587238610407108253,157130338400843564443795387540773098955725361032862,2285829400679516215599962015798723945831651252797833325073781918363195588218547195715188600479,233962301564951795799764034488533233312,671103750853197326016371161798315752741041863175961694631332575582854097791795107485926672712357459478929358579117729,81921844586571939210982807836708465910772263953179627386298702410347827360548137118332581414241464407341801221795,287712631308643323434062934179115929521598075843971108489771326666576962335621431680229772178355047063144820457637073355291569833,2971918885239053326224316411932946582357421381815780578811109945418042455595855543,287047691676386549546007584829093247312089479809605532101115599511987207395590290664712912644860451045845374497569764236127743675,24831626730934757008252211761663489016640590577861620991069633041945182209776842878654,44866987882458735513103107973295807,29938500454663990422103589874937538,10073959807010130778021449788174462688237848932455582265264193528867311291360311735124156874828200303938776772,285804709201802601688288722337874259657,1310991738580707820906123855740799936399371216725642162350088691122906229115604566923451540120676057807818095784049767065570403748509476005719799,4035079456979229426366314588914101342246747214023672198556061770590443806614861156495423143709924579657559355351418122055,12357672544497145865429144469986460829520553847728045526195380990476382890600471436491773991928432102424183540831738419602176470614650700,69726994941178294982382936404111776123852152788021596906774325333717358131049537286962850776746143693,157130338400843564443726053226871340547427756584910,3971532905281047964822313512912,4287252296636154093324900445550946398646588573182114233255625469742016215449531276743033849017108079557344471678028197842,2572472061417513197083709911355518686197070709042172646417845070951884669621836635089827624796572767879015778680165216211,314022468434755028940882557538515464623665857706063801096644177519315658571566249117691516427450178766119605482139604,314022468434755028940882557538515464623665857706063801096644177519315658571566249117691496620409550200035207096152021,314022468434755028940882557538515464623665857706063801096644054913682789858432504323342780311144576077553132166557654,314022468434755028940882557538515464623665857706063801096644177519315658571544469052123173966130264824361616494669783,38332820853851932243760077824525813552693586145759741344805182484579883427886984924006755953558769822800963284952,2572472061417513197083709911355518686197070709042172646417845070951884669621836635088497991152595778972703492674859151321,38332820853851932243760077824525813552693586145759741344805182484579883427886984599408974132617778702051398758362,636626995431352156705627001695769786351872231174603132470384445056665640592422847567420362001141439922950387435417563,641552246205901466607161881708287738077507198583411313303877981732196355813859998893847145283002054378051215934205916,660021936610461378737917681755230057048638326366441991429478744265436537894249316367947582589979358584679322804662237,655096685835912068836382801742712105323003358957633810595985207589905822672812165041520799308118744129578494305873886,651402747755000086410231641733323641528777133401027674970865055083257786256734301546700711846723283288252872931782623,646477496980450776508696761720805689803142165992219494137371518407727071035297150220273928564862668833152044432994272,80118163883001635291963686736552928864063977149638165991742989159784226457510777336047761643213901192473293729761,77713256278241230066604858605440647748031278219556046444138723204935244415793418289940933868867898040568592314338,314022468434755028940882557538515464623665857706063801096644128482452237368586769784481192385507998294380918708744163,1508504949279436751151018612058894144228583233365239910163006377226761497287876601860609275785450466966084327090606632413678029352932,38332820853851932243760077824525813552693586145759741344805197451088337222529213159516514590778351312923384721381,80118163883001635291963686736552928864063977149638165991742989159784226457510777336117094749222929487564466401254,2572472061417513197083709911355518686197070706328074658583709102238233875018493742004179777127741500920153985106994900967,314022468434755028940882557538515464623665857706063801096644177519315658571560804599820761604994136206316298804768744,655096685835912068836382801742712105323003358957633810595985207589907649460650402027243578398985725020515124396535785,939058338617239512155756035482590537063441552154921309151010910873177016645019308505973888042045550902014647864634724321025335457421078311317482,314022468434755028940882557538515464623665858037374590627178353387681234084696854868633408423050108236265644139589611,2040857530550633204190074135414366215288379145372012494059865946584415672867043136700560618949153740500996640284948362984728484229100,314022468434755028940882557538515464623665858037374590627178353387681234084696854868795746935297014131189874201571309,2572472061417513197083709911355518686197070709042172646417845070951884669621836635083845125230155811748665428352394440686,4679299420636222197724618875064186224694041277558562175879538877512192801255735315785353226382707422283280367,4679299420636222197724618875064186224694041277558562175879538877512192801255735424728912386864706520698957808,38332820853851932243760077824525813552693586172722979623843912693936174351594781204703233279952820713890521395185,777481973821225461790491243253609889050006400889052682575685226496272739627819908077284748349120115885637041890735497183573546464368241533890546,172635677713467540361295885056609559161457895290077928628867198610127219915945743576630545169755829604181294112355806724852133875,21073691127132268110509751593824409077326403226239587603117736737610919111633715685856843752494106964615991414906277366706164,21073691127132268110509751593824409077326403248473478319454986822242224593918621246696786631847104811682498610001383469985781,21073691127132268110509751593824409077326403226239587603117741674727413584064207405666057650356891828449841037825943101616118,2572472061417513197083709911355518686197070706328074658583709102238233875018270729107676600161319191837350884901747011575,22478475410929869877562204183025570872851956387836335750863051075142170864530941224934825286242472987993841398265819389079544,9761701313196302486008149411420704503700187190735843935549038395837698393263265996864931787017973530414395385,78915710080621432679284272670996788306047627684597106217940856182359735436652097812994347756041025726107944595450,77713256278241230066604858605440647748031278219556046444138723206031504573502650940592387087386775410123657555963,314022468434755028940882557538515464623665858037374590627178353387681234084696854869363654401780818968020780182515708,4679299420636222197724618875064186224694041277558562175879538877512192801255735414825392072581664321505964029,4679299420636222197724618875064186224694041277558562175879538877512192801255735395018351443925503532526055422,314022468434755028940882557538515464623665857706063801096644177519315658571566249117691496620409550200035206827716607]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5711323657206502076443799392109663107731473895058365780365547155371668584107166558701718522380381807744402468449375394072018790166499672825885865894609064073130543139609256490930157419529823384051235830680610912363262013243031932575134426402391689116456842825179122971993103091305538173066143906577998407639714342949307897115662464647110069218339329828266444389728691110421638683803559288598043146433350921139529668517481808793295832253098255785334823763896087737813161046185150009068386774462836085197087639584025894761308090477630686400940991296609400478974996533129697213405983386257552929418611382784585972160144204046616283953290346624757766154336114045645328561116729297799096933056919815023317607704795262936146868015658734331234219552271290979816445002305343310811688270223161874191673538672802608428075544384858024920388317344265629236675837449246255328608518369163173441104606344010092259628458810185640440189856311293767331018277095980543698865859750739063014485236874939701771401001385840812524265311488890592255079934120066115960774787378761417806220805445257684349097738112327928774211640910465313941674739997097068564640555665581052435027104158644987114873174801165352957029880945507010074832432531871691021009611061177527352705302214110653697615646738877478406956962377555009712171333033930472419494463626575060194814768854084454381348934824922525543911947924666471088733031404425483817272340691233718684221070988788717004635614888885095451203197432231186916050634352345047390411442255659627850577539241844380760916341710232571099982611456112491711430083569751932632133273705011157563938448854605107469431179725155024038828993615815219209693028856488751719760590396853310369815808928970567236681448072462131349048694821769090548817967371056460544642116658183316996883176369552263800962190987305763898674715982889296616961350302490545624148794571015022617429187985913055920482366041838507687186589833575284343533379864008242729236135084244297495869924788592326856293859788566301121897523983370320835635454676811810302889151608409759069438563365987871434618367493158221917867951862228138361834396796593619543992831017273431896063362101787096848441888715170928360843444479094770990601523908977798119348387530948261085333533988806017862205167936151092221719227951407124103421763004299106240813205018172784863169022019743368275334308897295792084092314136422332168600822409942519672292917484040407391415004503363979292291191073231489844508185071100551929008968485522433860513696747104394017081150092182883236221821308220378780392224893476229879940032637503159398635280001686578591597528831821814902754264872606644796534436321289757908968199777714324916539416494656593312504077743894356461257645441175683532560127930776337887275594498559143419456570843429381064135513085517721963880542281638030052921363318149858224124766429722302544555836412318353220014717092467425249356909133920280990168467120620057653992587761072503585808491792279038507448889903722639693363671945956062357610185820505758312447143213518620106976177124879770207604141084855616945425763773)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [314022468434755028940882557538515464623665858037374590627178353387681234084696854869363604884178214409036468869771264,6770979117945249234867638963946783134337056681141815282270012937648518577010879483102466491707643354253733889,314022468434755028940882557538515464623665857706063801096644177519315658036310239433552969520317585831547746037903363,285799435537612702230394084892914167827,362783067045782876736366749503533518354177414772384627831038740711338608603165,249805037834335306873685420383624558434479007078631387420175709944580842154157806795972179615011832085934152577553272843062587423,99757478178645828038646971660450570450421823385634,2971918885239053313058070413543461205525985911473688872906829921658739422055378979,87700089915679817700605974364813734154576490737702,3722385135804642839337668126577504850736900235060942405777371469321047356918744739502090304052925141352905295480758579240,2572472061417513197083709911355518686197070706328074658583709102238233875018493742004179777127741500920153965315785601065,898207368608240666728516737444350267302903696543882485091802403811814257701375562038060510320490650382604,314022468434755028940882557538515464623665857706063801096644177519315658571560804599820533819191204417887200398651661,655096685835912068836382801742712105323003358957633810595985207589907649549858828670168553914159639483353064221552910,522114914923080701495107927634515447807489073671490596569121180318278108719550497458677020078205450714896039640412431,671103750853197326016371161798315752800335555490620527595222762378615451939014870250917298403356299536140345927086358,898207368608240666728516737444350267302903697749233143845375380820722118973561915391693658095736275972383,898207368608240666728516737444350488401429609274620830839630970491002572855118495163065830351756297613730,7358114763638707541840009113144117389745387082087485317872045292026382399089668683448789918088270915263640018,7358114763638707541840009113144117389745387082087485317872045292026382399089668604207329072234219811121508825,5538237695725844056988400291869265616380653839367840380129154987101712008746900919553774703922570793950968906540839449087]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 54693971987374098845429193441539628615494923840208474810947609037741433731047456330018651449769537531589442918479317846413060600770155389120635125017450303288529143449325737671073763275231410809000846210152145042817932370166336017162431678439827577198116336190638832374175692249923554749265823206678532581436961382969724932953061608206842471529090784883215000301453487934029834676857481384877193919764448731166255283931060162241421265097656905207315043551603667346476963833646921100665230756280657973351576990065814810478145192973222734612438334397333760469966593892262441444203308031936542460926213484158467409892619221497845288089891663177312678148536018010643200056005435041902865562840586263247646801635748265444582214915692484986709993312155961633790219149573770764488535639982874776027529590403274293786523704373175533395736164371908948671837636291313801601746238262860774947041935474419298839522866531696933338402568956859816527654260661057385064059335477347225713346785415082241027215383003332631369960140948365945807991561468698146594746392672948308365001139226431891196027519461808266173204943249618665408168492878599366053503712135015899987145083599351457462868113112168191945109363782522577200702538359758942282190336472851733298030468637814850116332044619543215557893251254434918520190078067099237407940915801290974341136773220641369409153769992400474482636126836626654931128731006307837254041297887336458136579495975262931754680225666854255968736015768227867380236125834843854610550694965187394098350251444400032192087049637444562902029840715452173139486950615376657686934521743991651358982679440459240644700731551914675891820940324781636127795202767367699180364658972866371521854558754853887017210855668909514501926156929615404121187103212725626053736602903312120569155729615571561755987351389696078396338643278285906058582929650426370121897395477270538533023619190640517966239675024953533841419294197552237448183543291233254903652584299607034161211755489531510848732426878566691753145465721941567745603719390465628377671777212340220060135447401595494079932076938918958990318758594246263443156708464380404185736075755875403026752797554394460903415539462011251099294965843778306301561835770416829932761753807565665655556673714176330175120123054144741261803519334903819091180240139150813516332018678252001506861780316809654393734188429789122664107117220115714322928016561601274799346159062372644113914101906426986886140235069576440001504807515615334784675106425195029605219761098292612037522947933473039914002252490559866704203437554254966478704793805998248413356892824075123686618529311951456895430559095570626157777415716822780497491638849236700740176383494388695849754180969300780959149375842742625571223873601702462632048493537608720667461703251843033284371464884304465255301703869079488860969273896014210330753179345696958759484362092062831915389089137185671531115567604149344572427657717294)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1219691643706588112380994861314590930645513,109644454175810628262758390801312288489123986394516904918432910621559357629562446537723067203586208464,611520041609481727777164125540636761197056702588216965224986479827931844638009501029375195766709446357883,611520041609481727777164125531589399703333072897847344624603798888448898920511451172224420590399162266509,28559851261621995014984613944144783,40891863459698679828946869039149969,611520041609481727777164125531589399703333072897847344624603798888448898190314961028275047393016160564170,217345736799291556275929046161572341240001769699870680029371031168459959094577584361878476,314022468434755028940882557538515464623665857706063801096644054913678405041250181827015859110127742018975711189119950,5009572180864874313950528516354780362369704533179165447164754320494173384609127793274248148471766302897320933,181459093775937185064690149844252537833,1576254148449512767341602607603246832518855107015658432219781380969210535619565787803893481515796255654991748878145447728294154214073107661042687]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13799888910872536317395862355773699243025177146597777837585807531950473253323919271812704467866511274935605732451839663333685947212575170657566795054364902933142472898232083042196319873197979119564296923973814221291876517706061966440425925088093884394836320155573587659664447093282060519963183798737939983823660065277828394342350130564943333624316970925943246601749156076797141846964991454719897672588282508047692188546825876320598935069364606432525972191267107976891952557378002884003866888642659612117220399349605812647314382750832409488524388318146262384423716510785300523747996391875985585933162151782443217690742663688854011342946477038713567197173154803200477731517419180518851505135416243251583992703929616719007510875041668463628524856419039413816835532524320841207205829523986618395351746742020484391414591428270567666374012861446639339040219600517722488599454173226820569028012337266073904252126794026216080561058941061684142143744009019115744035275879320872079291744243799761465740965901484697933906808863063010740399047674754272617260989763227330033679368211005495721793525905072206599079523016207062877286018952837284274549790357424102464051862160514035809030413806514151783168774550217301260440863682151852776652101654185720764701444665133167822709779471446959518587612741450412389804162317069622097621025837257085344914198271657315639251568051825679321209350465110525254940101162943741618919179143874636352730243268268836965098520853336013112364086433913084859873714211724431328447900508673632023687456001168382320746483080574994335830887725738309497902336247186273091552345696729592895141097418836326109455059350967110322298004127975720181046766562211146620290958154411349486542632628320976079843130218630061242291186295790040088662771862948173862609466380862169261995540325318488861084115922877797589309306892368592573215943999209881589503925058255748012430720275322490977126380290969418668682762347178537996523087065799275484181795343893920051099092579223743523241957504650584193670387041001902389745973128819098035309572370431120557327968782643763126514164457301342557654745286916592874087698625845922808053433676446005692121412570589077061425436454350211136701848671043448211430852905745444988284329356023717695051087102736086002119457737055375392539563267408187742994877750157883320194881207871024175276758718704773640029042928678036412792730224554357916389495801906894613975053308356548223701862213451345357045946675292174634902067650700197748361464156215123822570487917567654765961021215741292834569902391654888465600827303822187546409160818273744276266665952954430277467502133353050969895308256030936792699091119490916975380745320670789624817646163880221387558862499628377617381589969441910357555422509527884439313459201534417136863747493306642321985951125280)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [19536142111980727347981541847035020999259789397930506771380022608643941018107157160114657147253837138997852138983772842602649400746554394,4277353774493230518941759058484416259667624529845314370529986228475632633947099659449413894202639865267098661495245648923,2572472061417513197083709911355518686197167050774295184992035812251356860563928881377015958115726054922126578760875619365,314022468434755028940882659395288606515216484609792597767944298144751431140397412049943983665602520397059580319872038,2572472061417513197083710745766205757331608964029071985890062513666858790972255274809398849682386647083858971619328373799,314022468434755028940882557538515464623677618502721580199223121612714460518057724777224270468287723859054006011802664,2572472061417513197083709911355518686197167050774295184992035812251356860563928881377015958115726054922126583159995872297,2572472061417513197083709911367749854298469701160308802724095691806096773942856409497352839719061661309313814402932257835,1674865130926685642725723463107479440441864562237639131245476802144710484320631692717322407965759440772252572246190491485088929395756,314022468434755028940882659395288606581917251359976716863258616504522297646217316351217926592431626110600107071222829,2572472061417513197083710745863986965458385860919853133769839480093329156418409346852705657302063827288626398792079488048,2572472061417513197083710712391406828854846085718715267419053544910100156451325127991649976367512834876355041308883137588,4679299420636222197724618875064186224694216527085327807057248377989448015982440278310815154690546280538682421,2572472061417513197083709911363675782892213410205280255414366327655875261529568854379005359227670830660336277929697850422,2572472061417513197083710745766205757331608964029071958921888323729612966094465341876981423520328545215118591198975079479,1414231471828726090639735890383745508650716043638501410047604405514992672706739946526129794451487891220673525213394732088242928202808,314022468434755028940882659395288606581912728010459758156525995681897213546789886602279209709218038960649144000164922,11585384217220924134520716414023643206866665829485111459961701750884662104231328947104361781060932072220353359404081910752371903211615315,571203542558132592495681185477487272037645851558464407423556863298737139298249909791496224279872604845286,38332820853851932243760077824525813552693586145759741344805197451088337162635528248129571088735260778016217871592,2572472061417513197083709911355518686197167050774295184992035812373962496355466878392131292153303175740189415027622655209,2572472061417513197083709911355518686197167050774295184992035812251356860563928881376351344117833596985674686225583289579,233962301564917944548451073385712039149,4679299420636222197724618875079023895600119200546826551885115466092464844257174392483565286451209868652164334,4679299420636222197724620453556784378694495237704763245397593486765622464940588651921877660415236530715604207,2572472061417513197083709911355518686197070706328074658583709102238233875018493742004179777127749964434071087424561329392,4679299420636222197724618875064186224694041277558562175879538877512192801255735484150034272562959715856921843,3742631031202629909793542411906172818382141750233491535796267429988220889002849525,334985658624599975632998432414508004598,2373975297808456610527352878524691868202235,4277165383049877106647924143181962484318041132160922929904554819811249750881460968143745560735666017268652852900496782589,40891804018022546440055358974866686,3742631031202629922963604888150773297028824512705986517803611709023380077886747906,314022468434755028940882557538515464623677618502721580199223121612714460518057724778846972177721166245658837540517125,16856000238653906218688987581537180491320646488777359321361380370384385531428377707472033802532103,233962301564951795799764016896077214985,314022468434755028940882557538515464623677618502721580199223121612714460473456234381785745714989575462018342296073484,384494083777779661770342917924752239127453443515650724609497272216508318528783,5376638963954068654585991346141934331940143929834175330749305382600039559935287703745687273786418872335932627979759367443,38332820853851932243760077824525813552695021789883005395412978712489558146928150759922197747224955156563472004372,314022468434755028940882557538516314593202776549793521709434494402605403517665486265474642869969494535884403049084181,4679299420636222197724618875064186224694041277558562175879538877512192801255735484150034272472883325263000855,1287211732179677784901991516364742964950085630963397912,3105731246830272542001016812886673127957745268542465779393847121270856052443600536124130088642993809445546609068067413902767113712922,4679299420636222197724619482259400782630602546826318284017789355661225051030233130603380760681323621936903451,291121134793357533458217373533487183132,40891863459698679828973265371280669,4679299420636222197724621060789036121703296216492933435032228830903370096219158029244207787504632068348949790,2572472061417513217242234178531681255428544499663486032011783643845752732563941625051923108419692107937276575713859843359,208410784414253628747831777308739446207383631158316165113949713548348757730193622829125990725820442415947651885625972120409352679744632075555,40891863459695875563564084185314596,38332820853851932243760082301042158663892388157049701911136306528995430928158889563047400060565039838474262394214,314022468434755031401639914372039413008839149193256833829874492413182986230133502659701536866325515634879953086035303,172635677713467540361295885058524004300155968799967749629637669732677763083434023256456314970747071985740287185675546905297401315,69726928163064919513790573520581399343201188826268310317113424941340219174701616327947945967470687717,21073691127132268110509751593824409077326403226239587603171681316727848694522030408792441922049538609932371729477110759273959,4679299420636222197724618875116077364156060383082369267087895596828529592998893034387544620810732046418818558,217631441990526265695286783]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 31840617667201235959871616533753902767749983387816215303350116518719376212552249806381327105588714248023130135700885749633026134350844805158941561999882736615067759073980943569493356978263322199969988080406377768465677157040857832221730964419047577635253994420699361122481683385825057237295491973158851213837484385378816962501121757115619309903311584015164216328802900029726671115655160322905451838109507669997599731432651316756803699272687992299157595644195201515102455772419650838421456990274132874478010071488265390907779403371898438709662130001873621388258521266112107579523116125162911963676362371637475050978510010913917747217769703551200677653990273512428700320110705729661504962034823713007498971931112391604279874900438104678185849074746885669052401617900442177710592455955570014283105934649049276815583307249155997540303445865574178083211014661794182780343439662743363778267347632187644524555587205390150756671133807811986604173193403694177971575625258963749603296850729179652760274554109068560495572442443202901166996859506267539399347878739423689386972482424840489417874076786662438107139448124500097023793088136561366041711787992763418954400166612984810830330718620826459434030427684521413256886656950581614962933684633946518648728878997625620548553714953600668998565101250246909059386188395536186032014699676735350750213457983020375874221196341864303944377103171297058686364296662180433604475133200862777846382867732551046129287499942854737012482858595257941074362170842798946839816564064474778574120455541666908301712687313256639952423187113025127638548158845807218701943775414408964751945438488992082743524932198442993266088819521468153884881187091355221237972709991633139988920167921850900166553080492062196816776808651311716783830171588898489567212852821820188447185047138763766186048834211491113834412653585165517842080524485546258180591209735767108188100263613374490066496704404942950545570392339176997311967044487004963955390145524391769186247349993350937673026353944832612587671028754500356069268048248430150754617394806098466715680059156063976053701790294785572130340203349390209497036079542552740863294549395190862289077584978185188901392385268518558226361827185935796811914693843242679049758540740454597119322822576294264686709960742071254006313651599148519164830318105097029315593988017424739968812276265965914075073940538116914760219967155925202205001586854380347461915577676295334086069153419716565933012429694452269754841451079381826562017055971051577102694942739345387595306908282408813452633819383866046382103099870202298482917527904106210376532911899100471031873373453555650744916070405692287984290757221368063860981251282351842340567639162587850826617962030952067532361930098675563107958616172065662292523183980259355159866419369628840343510584833959148138833479181190365070538454955805495984259474404361840730992577132554733870875748311228110020674974234086427804883452696354423402184375553365056482705246899942641490231886038265747301318243671342668555139237846950104057635776185573209285490131734041138501299437011051180558686076718888)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4679299420636222197724618875064186224694216527085327807057248377989448015982440278310815154690546282417731074,571203542558132592495681015028818037616706589731734529673815380445008696047449680212659353081172052784692,33103021987555305858137285286704695,314022468434755028940882675691576417250390724446715699291011411154968170324611217273418289130719726771670400291157568,82372764762464515190737588111292018627265842359074934114604222663315337904942419297116437707941041675812983092801,3550907604837934065805829744061679842667969142758685065205620783828413506756279674573611080311808411237385349268066383441,314022468434755028940882557538515464623677618502721580199223121612714460518057724777467768324673590688736154365310547,4125861679255722306473319542019305305845033214187606395038401220763776478852741826716342771026112602460689336762376500828,7486550686134151546491707296149991812401661890043975238513736503442060037086565725790448197253423163564111457,38332820853851932243760077824525813552693586145759741344805182484579883427886984599408974132617688610267373614695,17263833933492492376637080173230491436407632979403014896549539483805012669731402546339164462897252560137156526778424121515472995410359914,636626995431352156705627001695769786351872231174603132470384445056667467380261084553143141092008420813887017526081132,24831626730934757116159465724299473162283361664479305791619725719140002872076390545005,3147431061386854598672092373436209237303952600868322220063462734838827967738066456130059933196259709768366296614939244143,4398208346085200955749211573805592081646950292416617169785867877092317685122390699844816489239857637323061281319895021169,4199373111202884625542819264114,314022468434755028940882659395288606581912728010459758156525995681897213546789886602279407792922656319312821261284980,314022468434755028940882557538515464623677618502721580199223121612714460518057724777386638686258984007040364286424695,456864139551102285518018174823092443484959277313217586113098027717768026437241,10000225169259269923215674784754451405123567377097122410113266356964814624688995849880984231012536804818105978,4398208346085200955749211573805594070939895925230805911149131027149139844284373928509983964693546864053212706020647876220,40891804031323239213010296879462014,1355839157705511818906858761627954225886848,285799435537611493009426565084386637441,30493779032511634139854177292922919730771363168778245534689417717844341083271216649898947706910624033927508859564608500905602,172635677713467540361295885056609559161464360795715504156201709657591878992521966128677953424253892961367683893913853605496075907,35121170814043374442634635519911612490429391835158816454181183817311256943998102055443197562795114707112017747182912627357319,1414231471828726090639735890383745508650716043638319270014856170762287854520425896863325412727157248680866068434467691752729551681160,48481304142835830156835448535761979249488697966244451384607533746047334027,4679299420636222197724618875064186224694041277558562175879538877512192801255735484150034272472867931831776908,55769548285046665516366550726950949894499739566998984352475397282818602637,38332820853851932243760077824525813552693586145759741344805182484579883427886984355990343492151606029570105521808,1039012195988160476104694914876542050328698213810686537714214820866386610691235387249010325139,39593640672917149837963669644031637,314022468434755031128233573774163650963110955451955757958943372371121422579476821410777881396057177321047757911340695,38332820853851932243760096226882061498606770833040362017357491844495648020743557396144799222259616971359374128795,35534330794537279706862531516906463242184004195317695223442984208474034543093749777876350038033872757927213413592655208756892,35534330794537279706862531517006587634492796855442626846643736306687133151155398769601962019103379431407528667751036657710750,4337686864567539026716617616781348518867144029014287368887317249192356213154994260227944318122780815239965528712051537567,523346227616718028970324761407856896766019504409553704513760693347822450575559133614247187296036561915054724558730912,4277165383049877106647924143181950547953253617543942671919551807569457432442177007370656539042471717365904523156751759009,37848026685303149803214395532999202656747452508873136187854364553483972642300994910344597119762410324490669804462375744681639,314022468434755028940882557538515464623665857706063801096644349167796798227816403460138268425691149098652199574156970,6369132329543569860012306701735838425068190130867347158685243725515387868784116243961251156276162661341017214335320292625456218308794721240566838967,2572472061417513197083709911367749853994912855411512680276835647184043743236532998326305347662769667233166894678486922942,2248321579669120118593408841410,314022468434755028940882557538516253847744615804879677852530202978449762862315619771260612925182161643425306331166435,21073691127132268110509751593824409077326403226239587603117741674727413584064207405666057650356891828449841163935530103191269,77750719703443321838896835253098153246824872306718041865692867615610143522833792339133693856142581938891019085486742732345541672315621956824246205396719,454392716773027690348836441232605572607134484035863968046038036047750530598118052674085426229777824394710274646587120,314022468434755028940882557538515464623677618502721580199223121627680968793391952928726964374182516569847340701169399,55317554208909956405450771634457529867641750345950151097377327683419200103724439725717483558458033556075283855109,11374735894397386297235991329865087251144685321,34482622024944751614695956630091535,249128116522294092308450405783283124483319972981352044166884259330274991127119309435341302784399023606432943353095350308170741539,949721497611543898072649557794734088305184835440935744478186705033903838333345119740534450362570855167788,6752631129017328662774752396858482422731853142319331853712005734120575881861856449528473021351995750234568502,4679299420636222197724618875071613201888930964039718008844559439989855563909101922554408028837642905250281272,605596904350545241082785262946786667151318945354584606925054850882,169495880218216609485664560705197848414,4679299420636222197724619482222345504823267031225222075518368464399618448593717749476941217274041296809473890,10005235487144366563361793854993991842160092867281822365540,605596904350557231243689878331184936860326600078450819506028066662,1263270388254509905592885746537898582652776,21073691127132268312355559790469380338234730860456448845090319696190254980492545747195439846694655436911062580956423394539372,281815159004983350592168311875842783086,580888220157616769317089690533626186895728967094966715872631666548,30411147036412853064985187879719237277391506924826042899029982558173719363037195342158339365544989589720792187589256873621412,30411147036412853064985187879719237277391506924826042899029982558173719363037195342158339365544979686200477904547057680627711]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18308603195693866970354933429895852289583098034283338462403566680292040239844580014765246950258541062227691289494866318347253851970736834108697221705061998437644946961849156006259519449797220757010033957346746479713982371037873894659972710635369057155339502515388664819001780883580324927736229527545416760200809644659266085191605765454897064545413049320719430554673484316283704414358153542377603180913118960952367735940469922915948910378455385497268616990621121838030211109836518183132584296575896622905842175173910960344664887259018601111432090800205436858018506435178646710337215539046047164046255704424541263185102466267244798972796684887655411035193768501815750711575004071339827966079415205504969228915760823148506340572712969794799262332808557975130928426704364085276256617692829082824752434046937231586076260000912399801807391818581849612560544577483952838957267615818941832035037433630801112656542730005722433488099679527206627100422697859197814801462258519383388282586540866637516602298818615117026631089349171868028081358075321880426346211585078371843204817262036813135374392400133054998576447722665727615998550485339415032679214023870396744489403540550021742231028941491904941491607442665629234677246598378549641952626214480346378625417930042064094675323506550156580966656155316528248396480970322482111252007939236214535865910492973280327367411374558728117227562612075424308331968218563935673830827007861312768414658234398535619163352462752416901075479397310105917524233084481654008721381377950983005355058375536686493675312203458244014403113295900736629938444549230289849132991435530070903086802467611263579516640470470724983909971777036208479925629524271568420520675446771265032656405728848263299923326033469857155424031107899776587429620662785230475379366468950448425223065459823156504135924903303484583191162451574019337426726588383099131524402810152641486333845496936435990628464405560962566999124129298952235972817340165150243580708590569234746083747639560096498564093469966365411513047591950255524599635013174392363424924932496271319658766109395338454388263386046580254609246767050871126652008752546864542168104242019756456916520891500520490244955288350901811897821239399973221984610635410217584330980414650109559332035576623363852578438014628168529124060582626589185752369111414466954516061565798098561031092799996576172505187216035795159985777494790279878717407775052294603833083077179900212297465467080081097778501531957299333606113743775597706796312084097867543538013464721564883381391737116776534829124784454623728819346918208379056420912799515923899497457059470946903625805418143933510853130439980206883374066755536987930444039608457536143735176803047584655526864057754776349288260356677987389798825680547885867363094175283832611808562600878993462780413574507139109860910430525593633455799435579794475196977920153450860527487777223394395025442276530924827653596190635644730810681003823882287089829391750586678542346738668324892153969825273302800893760220647598154638309606756432798771541561374103452584208580991340865259945725057830461842315473322441957515003669378580919045162522257548880503695299215753350924136396249853364498274250505134750245718198424)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [238297375529634659263130478701390080173146138357589182668966531550579955001092459398440912255159377096262659386417553398885890378,137809479518555691643499157104074267919956560371378415474090210535388900673014595880876731122571360592,248586000563517894830943887106754951546,211367616681540250388610334545190795643,291121297082375147793082034157992655228,1227499879202214639444255697721423630552997435537608790289454832030706359807576631912355090487207427225981,91720200743732534447589155112434888043386671839614,19536819522772185064599865860910315500262504831,291121621620735845815213124993658239361,4287252296636154106766923281239210509085619120502785211692039040199128044921643317314843452489638025770347825126443661698,2384865665699124219850670960295228903111043,824295792116373127780121142185591606313612317233534918686409707120343701323411785668045962910810880719259,6752631129017328662774752396784366437375093947985328156284240003324961419802863261422575949246665627793471930,55317554208909956405450771634457529854976769621895808256280494107238083951025055837752005541885779597866664311260,6752631129017328662774752396784366437375093924947059101205321838428234759802308812960548791571794913432549863,1073195971638629803347934041487205483492901462664243462843155698687542293909729191807258653581293204116615909805907602078010510658317243738339839]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 48851489044272358181643461294514682242406006296298605130210706311905768463554436082092135980135393598479610328560872489727392268202857324251894867592687928619564632663718525612981360902634928614040635640693831515193144299853220581207635158974349061607237864600444395836436246278550299730691626854053292713096874846692809482511555678061015839529670827670282610361741971402756608827417499892819814892305830198283894971114933100251079759869390248465027182016392280356356123746296879810045874053161161306841375040424774608259870808170750587932363891057894197639458571767077570556528382123100741685211813069975880607454293042955781652724669076971712183236028239778643751267026606293135377068865879955150905653076262929676234320629472033329811178995218751512723048081346891803974103414651133072129955807652035143644402845995514490279784843783219164518390401646483704110505302709683784726179394139964636984544670066057594649429490975920282220434422308594634249157954708475076184019889711897503989395033186447088715697599493333351225529966703571806875005556596418669815490175955329706430636377858409421148039523346425528954942713008428114041463328861149686180632853811160952957007562127577989940413291653865900058565021962213952214239670195888997830335803746640997432352187724386918310953992200136828311873865998809438233792323731329318781622795168278984720423992998903598006637483827076669252148785375627671119740539261308757776878183552825536113869151251391519960674946787042813235449082626238218572737335225604664219430090088036785388229702946435031806793179454020030463016483111311065598039740783113232162935381159176267740184378175901539200100113332030472586519546144222825137541565165995948240048697920085530119156564938799790834779639965253787470973999526106139941331583158195160323934761458081952738760438915161688560756459311469653060667886180703600705947747011749714064166787325432318173514448917422027730730660385273604932313887435663140515703786874532709579918740243431622588491689415355662038761441738008736422745866964631516481336746578309081395470971021492566134886059962860068896104940584750689746957794590833235107024557356753802816105215024725361239272864819388514397801730959332388543382718270024292241691400934000931720767096219860644400226858431138738278155207671113393909470748217987959750372527681076303954721570748009962808570177563434535714667335965074967716062347596229046223114588488078525913019323949077967314003197063631554763645545957078599042065596479649492170367115443365089167779271922776550826076931644578259915769216861661052834215120454999447436042042489620711917471508556920960453311668051401382750459859288313502845217722577296698871724522497792060149441655492853924919600014295236804056603624707889319665425636912410546324487250346333799572867435954782100901477640709136016)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [100622044936080704074721819114452100357042162492082403618176606870118301507865020854426075348366113328,69726994941178294982382936404111964846774251183889843213717965668292729112557767883045386859462114219,10055750732293590596017876340562369275216545763064880705979176557736255355513317448852976091817508379643263964,24214861405967343416258258581232933703038806980812918026329772206197279677612594879019008042546100839470147526674241770282205358424439807]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1255093497269203704224160097548979386393667958700174498604602574615680217780820071457890770425590322612401367283851355951477382823257361991821630984250308913246970352771998760731526042680481136767483552882879034781831276462310588142238986863283019965983139703210073030592655262641966827502014666917851318456096101893215727237036903479835501416305455655471523992710098583095917116217461304530522895487116584125994173333593358605416253495884911532275636096082646684711794841971993078345425189075601936187788695252364501229131901390039602877865033031584401144267292327150136494011324873551957119677889637734705566531616534189772017495832241983307598948768133687631194216903306279875060709005477706334813830539231841961043619975036378080317126431737236189482729695837691018972104147514249762252627448376275144101880162017546428016933763102477190405020640860845604114991707893435798138245174425914423902939351056133630331403080771166132500021741612196106885670620434761249688625667934189422799465697848669053704359134526057055057592499779160746953040883138630651483031705512165143514767813162280909608278898302862280085440701476109281490541420193953700713572917746717557838296422658548360783802075185657671915867228499257631970010172482287385474468356225373304669933272927971082726601610164367160912999156875787642571308925997691128168931045021986085987967852482774967202755064976271131323448501530510762447137493521458679856160575767522598836138093955339262649619369627615931140567415839381660406826956911826859004342343822543001857189170351026046205131009558616016613201148548430169526986992933990787439029363713194138584975297197715218824690264964358606908170137602711208206834531808943602438260476901231536298666125215806324124434333379409056100823131586722729544160075999013427400877202530939565641478552691492238251572332205575213873833832488428074988550770971615992717202657700803066658049537185525260794158206936441546208696077331669169145901289080156768750982697106034035167345146028892507203809478301108280485036132616934273510029013682261461556537219246659999248352358964593466095974905600297147462442389931530780634910852896041735566666570005461936895858351273762296143352965459111470333074968679042295864468065356842987585182030606569078066358520068958260700322564885417763431681070316049394775671141366599967714811924948249583367603980906534951392058975688700388249165978124255989591153339126492617246034010584482188891721207429134940653214806802091196547287065868802299891906648910401786528815266997966784793873072407632841154348304508922707548144788695193596291388239013662933118178981241914869690040455779978584732037097987351319375923644788884992440608076917233621667145828259638451372286657659919210869559530713361903728451117742204895888589)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8511596062155553586716667041517550796368670994631542591158975260463544693728386144469205305638026]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 139 s22 15360 (Replay.Compact.unpack 139 15360 5861169379373326548662889697659760251614245821131462540567140302235576297392659387845372432563303957784440314983470004644678735532166776506008798848689272787310483198691014443954058272210107565580460924074263189837713788123519570758355888931628280693295086782508546026307122364234414137783616967833362267712524643243894637493780384902651479438978022362408519931964724368304627230474652863524377167940798175652807172187172213115642841064198191577667200673311408861259060667828976908112828520274992271536023831493739275705896552348072170064168603678669617356817905884775374614777237017739305590149199772946910705920789386102777982119162333231058636881577933967692179309237938668101987701035707653420174665178326634204087351024079698475899792458383552172)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059984216347492755134064954433420079413536677354667940665098248 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15498
  rw [show get s23 15498 = 62420940194195059984216347492755134064954433420079413536677354667940665098248 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059984216347492755134064954433420079413536677354667940665098248)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b17 : f 17 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059984216347492755134064954433420079413536677354667940665098248 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059984216347492755134064954433420079413536677354667940665098248 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=34 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b17,b22,b36,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have b17 : total t p u 17 = false := by
    have eq : total t p u 17 = true ↔ (∃ i, q i = (fun h : Fin 6 => (16 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 16 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 16 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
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
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b17 b22 b36 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b120 b124 b125 b127
