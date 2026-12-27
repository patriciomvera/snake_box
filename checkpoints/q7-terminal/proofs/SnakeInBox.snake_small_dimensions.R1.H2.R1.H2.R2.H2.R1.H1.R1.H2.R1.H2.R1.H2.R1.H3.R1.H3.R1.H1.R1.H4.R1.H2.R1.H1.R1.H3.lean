import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 61028197326863) (leaf 4292879))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4325655) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 85216110796811) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 703197093815532109814848192524) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 52228882915351)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 34638307647527)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57727112241189)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 4358451) (leaf 99509359501333))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 30239992635415) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 4210999) (leaf 4358455)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 31339772715033) (leaf 31339638497305))) (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 787387293610801321311109300254)))) (.fork (.fork (leaf 4260159) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 4227397) (leaf 4342085))))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 47834057990151) (leaf 44535523123271)) (.fork (leaf 52232641437767) (.fork (leaf 57729259987013) (leaf 48933166948361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 53332689952847)) (.fork (leaf 4211023) (leaf 4391247))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325717) (leaf 4342101)) (.fork (leaf 4391253) (leaf 52232641372183))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 48934106603545)))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725718556749) (leaf 70926889394269)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (.fork (leaf 69825498701855) (leaf 52232909938767)) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 56631493189671) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (leaf 891386950410734484999266664488) (leaf 4227433)) (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 61030076801067)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 59930564993069)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 61030076637231) (leaf 69826438094895)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4358511))))) (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 65428660084791) (leaf 65427854778423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4358519) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901563) (leaf 70927023841403)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70927023841377)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4292993)) (.fork (leaf 74225961426947) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4538757) (leaf 4571525)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 128106594902153) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 4538767) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 114909770817673) (.fork (leaf 990414902064831194602836918288) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269)))) (.fork (.fork (leaf 134704470073493) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 105014166282395)))) (.fork (.fork (leaf 105014032031895) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 101716168335497) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827)))) (.fork (.fork (leaf 100617462112307) (leaf 101717107974323)) (.fork (leaf 101716973494325) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4571573))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 106115691405495)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (.fork (leaf 106115557171361) (leaf 1109271653573455062324326301760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4506053)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4538823))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4506059) (leaf 131405532684431))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 119311441764563) (.fork (leaf 134704470319253) (leaf 1158785629216065251710269030484)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))) (.fork (.fork (leaf 4440533) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 121510733373595) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1178595087991454503741959667804)) (.fork (leaf 4424157) (leaf 140202699612375))) (.fork (.fork (leaf 140202699579599) (leaf 1183538385630951721292142985310)) (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 133606435217507)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 135805324288227)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363565) (leaf 132507192074449))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311)))) (.fork (.fork (leaf 141304358969591) (leaf 136905775456441)) (.fork (leaf 141303956283609) (.fork (leaf 136905641238713) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 140204713140467))) (.fork (.fork (leaf 140204713140459) (leaf 140204713140443)) (.fork (leaf 140204713140411) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578824415) (.fork (leaf 140204310388927) (leaf 140203773386943)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))) (.fork (.fork (leaf 4522495) (leaf 4588031)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1892455) (leaf 1908841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 138000454344751) (leaf 100617461096501))))) (.fork (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13825564750))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 15033589856) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825761358) (leaf 15033720928)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95668786282536)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 47 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 123156980039726)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 105565330604086)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 136351656640566) (.fork (leaf 13087801408) (leaf 109964048269376)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 136352327729216) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362894422)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 123158724870216)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 136354475212896)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2482187) (leaf 2482315)) (.fork (leaf 2531339) (.fork (leaf 2695179) (leaf 2695307)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 47 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2728075)) (.fork (leaf 2891787) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3678219))))) (.fork (.fork (.fork (leaf 3678347) (leaf 3793035)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2302099)))) (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2695315)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 1 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728083) (leaf 2891923)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 23690674200)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 35 0 (by decide)),⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569722392) (leaf 26106593304)) (.fork (leaf 26911899672) (leaf 28522512408))) (.fork (.fork (leaf 28790947864) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 31475302424) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34293874712) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 1 1 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 21 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 41 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))))) (.fork (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3743907)))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18858967080) (.fork (leaf 19932708904) (leaf 20335362088)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 22 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22885498920) (.fork (leaf 23690805288) (leaf 26912030760)))) (.fork (.fork (leaf 29327949864) (leaf 30133256232)) (.fork (leaf 31072780328) (.fork (leaf 33354481704) (leaf 33891352616))))) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 22080241710)))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 31609700398)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 18859065396) (leaf 19127500852)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 30133354548) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18859081782) (leaf 19932823606)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 13 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 62 1 (by decide)),⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 23690919990))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 30670241846) (leaf 33891467318)) (.fork (leaf 34294120502) (.fork (leaf 17516986432) (leaf 17651204160)))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 20872429632)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 26 0 62 1 (by decide)),⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 2 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (leaf 22885695552))) (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960)))) (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 33891549248) (.fork (leaf 34294202432) (leaf 2302019)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 1 1 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 62 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2482371))) (.fork (.fork (leaf 2531395) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2728131))))) (.fork (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 20872495176) (leaf 22080454728))))) (.fork (.fork (.fork (leaf 22348890184) (leaf 22885761096)) (.fork (leaf 23691067464) (.fork (leaf 26912292936) (leaf 28522905672)))) (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 33354743880) (leaf 33891614792)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 26 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 41 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34294267976) (leaf 18859278414)) (.fork (leaf 19933020238) (leaf 20335673422))) (.fork (.fork (leaf 20738326606) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 23691116622) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 33354793038)))) (.fork (.fork (leaf 33891663950) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20335722580) (leaf 22080553044)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (leaf 31073140820))) (.fork (.fork (leaf 34294366292) (leaf 19933085782)) (.fork (leaf 20335738966) (.fork (leaf 22080569430) (leaf 22349004886))))) (.fork (.fork (.fork (leaf 23691182166) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 18859425888)))) (.fork (.fork (leaf 19933167712) (leaf 20335820896)) (.fork (leaf 20738474080) (.fork (leaf 22080651360) (leaf 22349086816)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 62 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 22 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 47 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩,⟨(endpointC h 47 0 25 0 (by decide)),⟨(endpointC h 47 0 35 0 (by decide)),(endpointC h 47 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912489568) (leaf 28523102304)) (.fork (leaf 28925755488) (.fork (leaf 30133715040) (leaf 33891811424)))) (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 22080847992) (leaf 22349283448))))) (.fork (.fork (.fork (leaf 22483501176) (leaf 23691460728)) (.fork (leaf 26107379832) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 31073435768) (leaf 34294661240)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩,⟨(endpointC h 47 0 22 1 (by decide)),⟨(endpointC h 47 0 31 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 1 1 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 61028197326863) (leaf 4292879))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) (.fork (.fork (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4325655) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 85216110796811) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 703197093815532109814848192524) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 52228882915351)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 34638307647527)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57727112241189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 4358451) (leaf 99509359501333))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 30239992635415) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 4210999) (leaf 4358455)))))) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 31339772715033) (leaf 31339638497305))) (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 787387293610801321311109300254)))) (.fork (.fork (leaf 4260159) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 4227397) (leaf 4342085))))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 47834057990151) (leaf 44535523123271)) (.fork (leaf 52232641437767) (.fork (leaf 57729259987013) (leaf 48933166948361)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 53332689952847)) (.fork (leaf 4211023) (leaf 4391247))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325717) (leaf 4342101)) (.fork (leaf 4391253) (leaf 52232641372183))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 48934106603545)))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725718556749) (leaf 70926889394269)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (.fork (leaf 69825498701855) (leaf 52232909938767)) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 56631493189671) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (leaf 891386950410734484999266664488) (leaf 4227433)) (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 61030076801067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 59930564993069)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 61030076637231) (leaf 69826438094895)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4358511))))) (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 65428660084791) (leaf 65427854778423)))))) (.fork (.fork (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4358519) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901563) (leaf 70927023841403)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4235779) (leaf 70927023841377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4292993)) (.fork (leaf 74225961426947) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4538757) (leaf 4571525)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 128106594902153) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 4538767) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 114909770817673) (.fork (leaf 990414902064831194602836918288) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269)))) (.fork (.fork (leaf 134704470073493) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 105014166282395)))) (.fork (.fork (leaf 105014032031895) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 124805644050563) (leaf 124805778268291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 101716168335497) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827)))) (.fork (.fork (leaf 100617462112307) (leaf 101717107974323)) (.fork (leaf 101716973494325) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4571573))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 106115691405495)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (.fork (leaf 106115557171361) (leaf 1109271653573455062324326301760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4506053)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4538823))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4506059) (leaf 131405532684431))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 119311441764563) (.fork (leaf 134704470319253) (leaf 1158785629216065251710269030484)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))) (.fork (.fork (leaf 4440533) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 121510733373595) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1178595087991454503741959667804)) (.fork (leaf 4424157) (leaf 140202699612375))) (.fork (.fork (leaf 140202699579599) (leaf 1183538385630951721292142985310)) (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 133606435217507)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363565) (leaf 132507192074449))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311)))) (.fork (.fork (leaf 141304358969591) (leaf 136905775456441)) (.fork (leaf 141303956283609) (.fork (leaf 136905641238713) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 140204713140467))) (.fork (.fork (leaf 140204713140459) (leaf 140204713140443)) (.fork (leaf 140204713140411) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578824415) (.fork (leaf 140204310388927) (leaf 140203773386943)))))) (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))) (.fork (.fork (leaf 4522495) (leaf 4588031)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1351717) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1892455) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 138000454344751) (leaf 100617461096501))))) (.fork (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13825564750))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 15033589856) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825761358) (leaf 15033720928)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 123156980039726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 105565330604086)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 136351656640566) (.fork (leaf 13087801408) (leaf 109964048269376)))))) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 136352327729216) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362894422)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 136354475212896)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2482187) (leaf 2482315)) (.fork (leaf 2531339) (.fork (leaf 2695179) (leaf 2695307)))))) (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2728075)) (.fork (leaf 2891787) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3678219))))) (.fork (.fork (.fork (leaf 3678347) (leaf 3793035)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2302099)))) (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2695315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2728083) (leaf 2891923)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 23690674200)))))) (.fork (.fork (.fork (.fork (leaf 25569722392) (leaf 26106593304)) (.fork (leaf 26911899672) (leaf 28522512408))) (.fork (.fork (leaf 28790947864) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 31475302424) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34293874712) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))))) (.fork (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3743907)))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18858967080) (.fork (leaf 19932708904) (leaf 20335362088)))))) (.fork (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 22885498920) (.fork (leaf 23690805288) (leaf 26912030760)))) (.fork (.fork (leaf 29327949864) (leaf 30133256232)) (.fork (leaf 31072780328) (.fork (leaf 33354481704) (leaf 33891352616))))) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 22080241710)))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 31609700398)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 18859065396) (leaf 19127500852)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 30133354548) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18859081782) (leaf 19932823606)))))) (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 23690919990))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 30670241846) (leaf 33891467318)) (.fork (leaf 34294120502) (.fork (leaf 17516986432) (leaf 17651204160)))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 20872429632))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (leaf 22885695552))) (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960)))) (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 33891549248) (.fork (leaf 34294202432) (leaf 2302019)))))) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2482371))) (.fork (.fork (leaf 2531395) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2728131))))) (.fork (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 20872495176) (leaf 22080454728))))) (.fork (.fork (.fork (leaf 22348890184) (leaf 22885761096)) (.fork (leaf 23691067464) (.fork (leaf 26912292936) (leaf 28522905672)))) (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 33354743880) (leaf 33891614792)))))) (.fork (.fork (.fork (.fork (leaf 34294267976) (leaf 18859278414)) (.fork (leaf 19933020238) (leaf 20335673422))) (.fork (.fork (leaf 20738326606) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 23691116622) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 33354793038)))) (.fork (.fork (leaf 33891663950) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20335722580) (leaf 22080553044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (leaf 31073140820))) (.fork (.fork (leaf 34294366292) (leaf 19933085782)) (.fork (leaf 20335738966) (.fork (leaf 22080569430) (leaf 22349004886))))) (.fork (.fork (.fork (leaf 23691182166) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 18859425888)))) (.fork (.fork (leaf 19933167712) (leaf 20335820896)) (.fork (leaf 20738474080) (.fork (leaf 22080651360) (leaf 22349086816)))))) (.fork (.fork (.fork (.fork (leaf 26912489568) (leaf 28523102304)) (.fork (leaf 28925755488) (.fork (leaf 30133715040) (leaf 33891811424)))) (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 22080847992) (leaf 22349283448))))) (.fork (.fork (.fork (leaf 22483501176) (leaf 23691460728)) (.fork (leaf 26107379832) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 31073435768) (leaf 34294661240))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,329669314667782341886561420658827857925,1862084285640941804983915515913,312389269533495926504506357522828562449,15659842670925289361162544214577171,26611551472501694385986224773140501,20771574467875787060727238515757086,186104251986542214890497141950568992813,186104251986539797038821883895200616494,43974660955555465882030788471492661,4714380351965818014967838675006,4476666847251496850742612987967,204715715923834479875035254791665913955,26611551468874179003327384360587365,22717804197570936019325552790081646,42512821916204311943080085215842415,225985959915699185630443369616426799216,1980881787940040924049445228659,17525962981982469060043605337935992,17525943174941840493959206415011965,32886730854116157514563312765433374896712696565889,4496476306026850073976747790466,329669314529127012267222960764056244355,252573765135816229811517976824885186694,225985959915699185630443349819848954000,22717804196366732980586534314741908,281815159094122286975633414628268478625,334986226591506927531424742891830644909,1889944936216180006899056707756798277670411452121530328706101746233562218312601849,297767842768886325413528389975837511932,43567269502090665129625028923592958,186104251986542214742670987781759832434,69726928158984381448222111397777930051672558736038250495474873023299345880080781802814329752748396915,196739373710084838569004015051107209588,34400878286054996355003299541553527,145237709176,329669314667782341296265610300122206585,110339658107,281815159004971260743622292214492959101,24989711405599679413259709092335999,147387617664,149531234692,129667010949,139865002374,149533528455,3347527697054309484932488565128,129667797386,146311647627,146312696204,142013272461,223676219365146526047015311,2341300877964058310528334680027441021751696,3288099321908733349556975440273,1484759985806680735895459857299617038740705919328588179,2991094064391856910206391095701,3268289863133344097525284802966,232140322929415510847558039,291116590919579592779886721049558716824,1393966071032206892330924618769496099525018,2341300881777161219535163002824500014649770,1039008216613030286807104267582644101234875017739063375860777489586914343664739018078611935672,15482428917482946616517070942858518678469583656475892303299530961634370546857161101755,233962301564951795799709967101868380605,162180745131974368052331511499049046466,329669314667782341886561352488838500803,220668398984603230484223859161219600837,15482428917482946346897857011387158312581162293768803781498584323625512286279367233992,289791906223162394432705172794662064585,2525698731155825208326818042320,230706168971701656980976793961567221695643855773647966458024753773653440696802,7258662227143015375435054730246723074283705592666573246949,8511587910032273126018147510170627724825372648350932435137424043268884280659292545359519254942206,2525698725547870859528681230847]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2895619876665719904157859431964421891729280499780171207354739343391746971335070424801880635762256939216523096876039357830462013603867101331709269680001919121102156804459797698237827847408573725481887897594850608165326565097864868375010388526339556229398964292817083364203286812117703089835113344646074249958000959529497174709665421206447369268350823806970969822147642184726703871072247364185064397183129303462866464938456967504592233427718773283286287517894349786887872783354986931238563609339424542552151492876201874599677837188210397605274268143066605852276735612684815083919379939647241924660169045798869479532082453606997820138585551482843759840042748336395395522384274811209032476275412581773810698874618141380691274399710661168981646249479843005906886105655466910402018411405645700410694581634872247131983598278826194393082289288698859745242837064493853907977896723840825175294543307635612900997935460402200915567821435305439761489509668069505159518261134829813012360546440580194005870792473452190140776274989521543191386805356846697018041874171101311008593065417730965160992177377706575813717189324348284354981556886104013520047996031099516786701400014613934394895046718646517557848649756293206545271890444924747476849388034585668191668835155576960420319336466408046948845917615845051460759627021395610347400453349274011441709407857989120430899433082304739428359761819621590561034592174418261875756555451069963564253424826978854997045544681470444108023050661025436128999610883782670569140638118034695461363616658857533288066883078315270969094721047300817804248153982648420484413304205319583247039942741491926405820749959905742074121817513307105877692620542452773674134148561488941882717686100680475665362021683732261753629925882768426095692717058636563819620533345154506241106833684503352200552689786039117222325651412233990724267887872166765907373776325803052370236175309861310843637604208347608716260485885813168829260773043198225435509820756549429894145862136058446278919761754320478615263214934251664548293245960334855943231986171629743104563078181669630938930300086195159279926771103728484955739870466125629887633501171176222985977548274235528034318847736060362847052304922922411767223294472310841103779719270815101902733137609699193828181217233064095712041086220749325181550969700822472308936608361224419438288199685692427087518723374476303964493742033293023651335355415265680606923139682023039516257021126483085174249804265284322574049188217733188190036114349247553158967611439858221965905344629291858331051736361152950606618904932330173862685767751397499544177830895825380878057144392539231143512635022852251289383647153236275879103542389195018702401433125262084542144794181040817798343203000023716087503755685351764179598522268743179540123510485278423991332977146931377435753150198384704593379163943300746405749906661972483273283110758191947159783703204641896424336060163882413329821204678589675468768068033260699037384849542777369230694608987176429839419924064598064145364739087775924594512227940349066864516982025212357492691782003721968602088998872469459762460817399421013516508857670)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [225985960004859882678661500509356691979,1644360053834124851057981014944967000494604,196739374185455023761037313553412002318,24016036828635119678110564402598418,34401264525765547754731697400451610,186104252075671479867369263687937561121,43162096766047774152942870219264546,186104251986539797038821883895201075751,43242750948432238402841872903017320,1807715528375983369304425462182405211591531,66265298808847388578733,329669314608361220000863092695000159150,3149471794041146863022618121135,4199373111202938668743448073136,34401432955729768821830085427598258,61630436649002557226713055563569122723122061520743488921766052023315512214657286977130662578649515795364003812276,58023075241861949388577029174166779955288866406390302973922709606581478721412007284403742298928095937226483012533,1414225378875801233131421803899210873776183435827750326483178540929020149761835463167131121687384668695166785081086597968670547350457,2700651025758472944734267859712008238142395,2911758290802637286683556647868,21073600335058588283232179342198436130926617338288734412385079242181656118902252448586064420926725239061749091896255701947326,40242836246231324739646833957540799,148459852736,334986145461866096401557601740264313794,21073590230905121007817911422483121166512753290241496825267371175850358626630243244401283313900423074705699745161320912229316,40891863459700451058728490971698118,2341300881777161219535163002771723456517063,4536095224758220198756466627528,41657524977320113908159717963498964063937754141644,285803329997958016003047179914728379341,217629081023360848446100430,157530799935957794319305609294675448797,21073711303422216413535998551098652653945333379912917189823347761147365997108271775741470030845664594975898682949116453032928,329669314529129430118844100839923422178,334986145461851585601670849906387719139,83725525267738780234599504825429284382888336221642955638943301999029974292266282089670464137251004623207979389924,329669314529127012267078770800868201445,44542568424457712653901311507502055,10527002642641606721080588510808866888495141868,19310735824332138836455026089268206,329669314667782341886975683652945974256,329669314529127007691781828566540882929,6277865082086712328311685963819306733892847742378801107954,220668399459952862018772237913366631412,1807715528375983369304425462184607456072694,38133366589275718217158620500136952,220668399459952862018772237907192353786,334986226591504507170974256626002564091,7449854705543512685574545346016158819494154035056974042440683607515028368742426323222351956991680438629143548,220668399459952862018772224714126824446,196739373878445892985137235465131561983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6069761954121826833453059448787693811117010649991983234829365074911941722238677311274353804297245964025262722119102384357158297802454310684329471880969558627878822334831064584194836014834549164303385257151538272655205488456275586252903515734839088590651935057089934742849427512245703959561079196314561682622626399065517574152502160843476138623510584160930257197325069996840390829225601268619206004907859335922324186817928195648868270660043152155533501331749270784346072669277778646105647849494596815579655211561256623096834854296153246479568124260382150241161135423207471596124835903463313116182977571284311956407173367792945418538628322176822940704838840017980347619530032663865145727058606890843893457508010279028052739656947654203384094719009679916374667638997293761213122375299814168850309042169753027765156113277387896736258086994458239030003619215592635135628178263093930755215563599427316150455680288858524553682563417329752199479632871455857539947090300728526130835002515127187386595061482683784408202347135032963167270386111861404744563636666188334655835635102955598540161192248180423665310860257679479310311608997430269511893141286733874367659474849054287644886698987208773907179537067079683436653493822510429275195382942911920133416443320703641933864662858306115027739980305475101026854024204528342995858259799645190321136200909018165737513056473755026452957607555424473573353982678704501175521230609284087976081275878331962152317801870634412084695183697387635403104173780204289458774848104927151381336104086384619327300207186638362140143277248649051952326538374573033249896898659129930535137824945708632294841542144199371259389242006423811490599069267752905271064306142729183616592123806347327666839804253661078617479330201558576920045881136245310880066124309686128535220178095774233257262041638175240857785566476213856296668888387527044391667227395968719604116656540872790974317614029772602838140289107041473734772262987137946592397931038861539771872906860986714870189688729723639029163887161528285129324849793501111224750018227932251877314775369194574355406181771403576234085057047542284988791884582372607447081064278057055644333391178095613676465094562149636679516077416720766067214320780834799787616342865250984119992682145037572983496218559576008719901235871040241578358190181288672264670711806625451301483229322929631341147973124674768076844670096950961064440018870185728517373150752332914458780996269917436676820412296696081685566116011408601407573053329670283112344578316607555849634860092977407725293763807763519532820895892969741417734164552573650100293026088838838416051515598035557936427267366430155470713511462531923798087603502129380798870713889994983243766897896449010473777773879140564400277697397143326290384763304896893667064673351129779122645785710543076599316193086642766481595134987452170605006964642033593268239305624526796697794905247845921939811297704361931776438669196858888370579132372571455259935746677333138865565717400460681716419178101750358181258288397849493443425022425732694710139954054634763060368)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30830976061325863755319075577107462,40242826342711010456606833787802632,200727545010068633427437175704557556747,82523071465358577621920090759873143824871986756601895865141169021605483271407602566617050250078003047255628682253,291121621541477460303176515840265360401,2674044785497858175912212894738,24502874109260193320881697697502228,24502874146735860711267074377716757,1644360053834124834132871930343378427253786,200734117808355358642840545602935657504,110356576607101797108096338200095887757124739273763,329669314667782341886543331485206189093,26936099741556029352577140663915561,676029001444217467878769383508362117621089580976514748775331050461306787856994680513631755756321345532315888051655722,1644360053834124834132871930343372253205547,2341300879505531343926175861288243801035822,6277865078067582607884947680859791398270230441510533076023,4199373112531194322840518399034,42837340469862738669863241236419648,43486615319706200879726026239841346,82372764740061052295432948194412547348904089792701770019852845883887982324469508749802052132383792980542053520455,82973991641251153601772655227190617627912264525222299906753912372600227834898848511328759075970293768518228874312,44461359499843887198057040104985674,45434994447018386152554990564086860,138791064653,138791326798,138792375375,138790278225,138791982162,138792113235,138792244308,138793423957,41944676733798531495709248820712534,41944914447302065171209562179834967,139867362392,139865789530,139866051675,42269195287456958222492404841288796,145238496349,145237447774,145239020639,145240331360,145236661345,145236923490,145237972067,145238758500,81320617662978375009240676694317003266855637291560836091339036044180992250548923043563636362905001471303277974629,81320617662978375009338460887050924360639784010790842717775979528641552681218164167130314981107416601583746651238,146312172649,146313745514,81921844564168476315580383727095073545863812024081365978240102532893237760978262805090343306491502259279453328491,44218049870799285927118155486925932,140938351726,140939400303,140939793520,42593713841115384949275560861865073,142013207667,42918232394773811676058716882441332,143087670389,143085311094,143086883959,143086752889,143087015034,143087277179,43242988661935772078342186262140028,144159052925,144159577215,147385390208,147384996993,147386045570,147385914499,148457952388,148461098117,148458738822,148459787399,148458935432,148459656329,83124298366548678928259797792651214103880161489122425752042235510317728781836942328143757193664503835231804036234,44867086978116139380684467528078475,149531694220,149531628686,150607008911,150606615696,150605436049,150606222482,150606419091,84326752168928881540939211858207354661896510954163485525844368487742219802695621851197171080837505411184154743957,84326752168928881541036996050941275755680657673393492152281311972202780233364862974763849699039920541464623420566,42269848960903835281478738002482327,42918886068220688735045050043634840,43243404621879115461828206064211097,43567923175537542188611362084787354,127616597381139409817474135336864093339,41945350216704183943947613135672476,42594387324021037397513925176824989,127616759660223279954587549687678735518,42513475589652959781402306807207071,42837994143311386508185462827783328,119643176755431519341325997778791699617,44217594224227918884573400583509154,45191149885203199064922868645237923,45515668438861625791706024665814180,164840174510815104376209949159571199141,130279922101853633253984182421229278374,44217990394058842542234905365320872,45435034065935641765066899723588777,34401264526974030852492955592594602,26936753373896771997326899487872171,36672854840490146402280107889759404,2931508511770125558515583161517,37159692081219339868212979138925742,26936753373896771997313700248065199,26936753373896771997326893313594544,32291636424574613711617968346076337,3763492480381300689683561190578,3624840776211147409582806471859,3624840776211147409582807520436,4516285764802221305012859180213,4516285765982939033117443495094,4516285765982939033116906624183,3307908780684068547398021354680,3307908780684086572792720856249,2753282622960706511864854680762,3704068939906147500674024936635,2733473164185317259833700914364,4952064842608042356492755145917,4357848779192263241168394654910,2931567749578026538715247285439,2931509719957967308410813945024,3248480404358026903089242707137,3248480404358026903088705836226,3347527697054273456135469601987,5051104882929962842485103203524,3565412400770423373424913290437,4516285765982939033117445461190,4575714142308998702820923479239,3288099321908733349558586053833,3288099321908679299764377228490,4575714142308998702820921644235,4575714142308998702819847902412,4199373110022220940639400629453,4199373111202938668743985861838,280485769175762097949789580204547708112,2733473164185245202239662986449,3803107770711898492090389107922,3307908780684086572791647114451,4734153542523806885168571946196,2931567749577900431328611144917,2931567749578026538715785073878,2931567749578026538715784156375,2931567748397308810611199841496,3248480404358026903089244673241,3248461060364195340917863093466,3248480404357900795702069695707,4476666848432160529054062220508,4476666848432160535651939325149,24014927634359034497631122274653407,220665883688486002845391156710414390496,34401432955729768767786889899152609,329669314667782337311174340452933965026,4199373111055364716153771660515,220668399459958907385740074008964404452,2931530272877618485211369182437,24015403004544226530929624579445990,26936277996459205673996728802874599,220665883688486002845391156707193165032,26936278003712760627722096963097833,329669314667782341886975677055876207850,40891863459698679883016460899718379,4549711394572603867728902718383357571207632109,26611551472501989533895802172478702,35374939035030261663501614721930480,281815565128545608079776399151200638193,2572472060214875917054794422607032945202311252959803433861401301904375260394634135396992184062391535736892645027944174837,2572472060214875917054794422607032945202311252959803433861401301904375260394634135396992184062391535736892645027944174839,34238985495089327314007140776121592,26936753373896771997313699174061307,666178499895118848075933332622880787670372667676334819371424816154459165340568679084716257999482338526430678212515073,3000315644748617390101678200291971399709618138202186646035443909045049232297899526043259936948663170085300232020322375360067122861318,10055269136042764588150413921561608835825971726961262372789963864604237091469228049783811562903244577758614792,2814898823222011153470953464510555282019593,372203474579307724337596985681841820939,329669314667782341886561352488838501644,12163171762660447947238513916862617852124649401321390511374,93546855044296986888230158123121833838913463784723,297767842154864438117377160821046514965,5051104882929962842476510156054,364893450828653913605018805230894126359,2700651025758472939899007879572004011414808,2700651025758472939898860197533023278109977,233962301564954213651421258353375974683,82523071465358577621948619707997591083423621376827085659708953155838084529761837272528711629403908694433522095388,19959772941321579438559091086857501,13470597561009150779875443102776468853170017566,21073590234599510118993718898512130569405139728382789958702935871578391226809781632219334209585739837093977787290895450740001,297767842768886324675622604828579992868,110356576607101797108096338201424233487612941473062,84326752168928881540967740806331801920448145574388675320412152621974821061049856557108832460163411058362048156968,1677031144686099795064038543006562897466666,421300394004106016770795557618464612586475018892802903554139100464,41378641290188386404907991969535282,41378641290187205525041505243731251,26773880095735248403402004212553012,2572459744983535236719497155566443923995842393301782838177514082099286730550553965603140504772477617864486660888378578232,21073590234599510118993718898545525737201167293281074857318719217150668999655540991112263096112455564122297929252066067322169,21073590234599510118993718898545525738196117315531180208546246561753856691528599952831179517323025988366570660393747281450299,4575714142308998702786828014908,28559851380096725463352052007572797,26611551471292768566371595600467267,233962301564917944105729211220783797573,334986226650931676194563843172215821639,26936109651121710621469840138179914,84326752168928881540939211858632320898192685937858800204566850091554030354357366900917879814399924045623943337292,41378651200962698327495741146076493,28559851265248772599960081387230543,258732558385929858038109520,68995466188581298229374466715100483640972201994119980036304116510040519717416699055832822637584150448072151897425,26286993318060046824709804441834834,204715715834672574343773432228915320147,2852979875018706573924323388516237779998036,233962301257902770176704795057203451221,24015403003335005581424214561461591,2918337352985941592883281858904180409832792,204715715923870747649659740058528388441,24015403003335005581428613681812826,43486476661956663344217073532376413,1355813235325100650345196425946160530462048,34401432944849288871359028661458274,34238985495089327422093531833013603,83124298366548678928259797793076180340176336472817740430764717114129539333498687377864465927226922469671592629605,34401264526974030852426960467105126,372204042546194121397460360335843202409,233962301564954217783582020451196474732,24014927625896553688260121381279085,10986215187275311417869046366329941424718627122022796662126,297767842768886325265972458382814090608,34401264547527393225536329593558385,36997412994932236667391094057833843,36997412994933269703086823031706996,297767842768886325413546408773467247989,41378651200962255605622576806565238,904041075565377917918433631717740013201130757940319607,40891873363221060705815666282468729,2373973971095984761285114265297955621311869,24015403004543931401038843735184766,5538029579831029496864793334971733533668496199630448075066670198853762608974823316979012595655925963452007957070801376639,122965922503691913904022658575961429379,1673841545951989846621624329742223776969139599239907783659205707321193362268807681525027800754630058805818651304526872999177450780892677844080006,41378651200962255605637966211028359,172634933944799955216219658460120205653844385385473288195408572362452946921842105334773830265745444607364629493478790720502470025,297767842154860811782766282090261517707,2572472061417531545072638632922753027166504928302034285080824554963091992740655815875752160631865401212251381634703660492,2700651025271695116664775025046064295482830,5392486335268247272759700901990848625470136483550482669009357865752017,4199393671353677495840956224979,297767842709465203823068131546644878804,341209331016003751301620348967457477845609780654240142347871584334885951465661287852292561908612936795546192493663392577532040681,184602501414972297097076973122534672914085403194465328507882366536708167510478556590785086503494221955712847793060421241840376122549421479423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 105257300028247897912055423075723506634343582826667788791717996070156425021909142976776313673218542551837895973455849736025609689284676684805030836778949226313038753630917551789700714767995477198547227413131649462637760083162516204030232690233960359851617683734206725647995292929231344733423361071874093021616393001134319664931612382125889994314882227430271370912177536061357814994574991289775519503560576385867926330880321304999925636581928087502810190379623404035397963056917647766743897826025806603365067252199539282461663119534215970137357326626551117437181188914765136947527449993766760360664706297465605382089054517606005444832027573081759377048361026669469708883996457941673693440885611054871814336547039492839775702051901873679661732704292773017976367655366692735057021785175285586073897652406875242541716064535118989664769558721432200605744020156972850375706542586778342993139713171882054260498538119101124711653597881067733420016808141571958560428744810050694578034633085469444994330046669393375446588309745771130116868696504770541056193396072285824389308288214043052929966151658128857283338584710999315563672751032474575767064620219668328050807488522411564663561607970081008262663421591552245427439746783278139098262246589793232432978299708455745544717516010452440623620822996369968105390585604159847705293981418241807205880013850024208245669038460733957572028701231613896858256382966079256549216186431171726406782541675253942523707457794814261339575263657774458901627895634154288363098615152791869436640862774701489711400992152365720041913271576242753600212760360991264074822641762862518625996795567284168267250862360957716769021099057397766478041955956983322425613464493078033714716506320369687552667490356032384451070983093263229704179945672990398369727649093204849586443845235894424937147852266443838498006092092146609948682373587984262960338992298750661501657523115030444472102937611397635110705747243580078954172472026957862413249354288325501963111110364523864525442595791475853488429027834920314340346157067008667358987334515943380652074222848522367790897877018305354691541201271276776178666809203997432037323969753065457852020632727301399004656177605114870998216777586164703903801892724074421445242019004056850524462583493872989383057258781540719940153185829585501530141930400709060549800443989781275261257206578019959948683987905741718548303782752834236421433732264863919675688844743390988464518149057477276990147006325629761573618885972898677795088514844010937026597077888379494908596951048125821661249340500925924733773914328466842026924393581824439166345882436283844873414562411150415624420226114592090595954756266166283166023344302175057191538290989096933034256799817474473051270947274391124045041234155935735547050495768237088158168839444697365228039062713649899224107846760658729586471328993830440166826001991955071747638646774551114547294940271515750599516578093830777257283950936757380340671068693586622692322414228581415783175808097838884319300195576256964877590599101934280004766556944709536587733842102348767174432939999252600469356610211626514122836314313863345102990540586261621271289079105161272587736292380064612318937320627699606577120473006654909636577821810689157912931097587545702048615105221240455470733965996303799350386397769684427623354786350414166144800990702981468565979564924093045488217060824604314985538926870531790520737126959213690978538207423415665743721541151819243175552026302242885523324918593149074802127588058630062923703928330964774987206657585192156679083277876917210003968951318777000193032061061331240624973491026553777944159021477088004027898062073180403658821523982558322414074158316341921791809309943113339410870081813013874952534079301291733583481844940162294228690000487859311197152531555545795721107539607058021264364187489649225496161761961385366932847994526215319853327224191958184202629718650235203644425260828258901667187921893091058471744688307278359842120686784818145020644414501840601147885483987340295477135969)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [297767842768954025997260547760104412871,233962301257902770029004739477326796488,2931567749430542671314674816719,315254382208480517591806673831591037660593689413614281322591469912611760098151948217276772533297489835462897380202250,2931530272730134617810258925326,93547211872573654030930379430357790524939380201319,571203542291081248575116557256973054892714362445952167751105243716150566712132458687210176771892833261480,2439314167963271380970591424918931225188265,766340951912552157558130682110562746937267883332081586,334986226591506925170187438473491519411,314022468287966639668571960220927074689357475409749739906631622545929120718986391054393570132231532103147184803911611,233962301257902770176578692055997323200,107672989922924603427946649144337168615704443799778809363175380,68592552499227378309660606224059118123185032887205728398136449880121375436352930555515980224904989876440845782184767197796531650887100529513635976923561863164164009038019034285138751296664368003135150079]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1173416451889464441012256215487870023689427868646222560471604995329215281328904710320031086155986020138585720822393968463141665451985059683113363630482902463354275606489761243653028230883055205058281340187605858018597490009757804332766662212398692473043525958850832992304136064556284661117109240469955717039278572717500115970860945095761376462329537958983283080956723882579695293174291894810557535082196261487984652291566032989915753060065888534927094571293875415234033915450831753680376568393617723155190734717845538555444771266117206841335658136477588022751206111721127625029636717419461351865201390075017474207688834687073549339932404905455058499257389802597513317290141298962240357055771576625567287583229267557147112397636840460324643675567477933036026889752663719357927139142116030901076674457472241404324978074013926575380875106880286065056779969897189674897286882016877369124936183390871730981920816918853146085576127432515257266293673418751202187538772015304254985004118565458273720407447693988930555327051558998778195107148533518556272881119969712071365469141717579495866354275883898872924841146071391104990235543431385357497399485634484227222898660121150359300962906217722520499121300727234186422234317451141064447401650519595228690750125671491704926419748855593125132133913068252855250147715560074783748723066149319690387457149699470711358012990069683074234477630923160484922196800801511976559878468471569845191478469490363889494619572981489207926824229308717150647724478801881659690600943777527024819755221225142019052459349407136332015204127325350446367719660349967297833243772311370215645641597825710293886987752872186884045800647456282371011714500614737716740513385043943350142685640461388514238391238158629865226954097308010802813258287854679599862095988876602527457012773418940050374732660636789452786380886278683395482716949554401451902538633353874745395327323966329243864174325465404078101435252021715660294544331841250348783974754297688263106823809396467577619317227348745780309418684441403472391451147500058362075288566729976446143292607152793453997337438956855646829583926318703378637512131249768934041209206801968036230689219811306563939486673326437571109116913255055886043405231963517246172579488415021535654784657750357981837917266594252311513735970644041696529291618551598226415109082363132564915785623535718694364905248983422091809876394450772372844145623997471459907030479852370465584412535323757082618948237720024230866613722826566640738900663525932058190685008973870345608475173086134613151467366266149894209280307700246840435374619025551076883936288544403781396656083746694202421761336123772520077559829056260602702252249248928413611795325064779871113155611606401093093476222909161051786017066084952634660490839717)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [70713415545545460784008519118240854196401973908633625456547959,27098388734991847698855393933858937,34319877384939780754012693474679049,334986226591469448026535107444248156426,8511596058176178463922687728061870558451330090201409113137599428639076041602199442418787049118008,329669314667782341886561350289278376249,1484762178059136712309389044516303180361157172960598333,3049094187148236516265884678856758157973822,26611393006504373730557868005103936,334985658634503496390561780943600490817,862311080207371770828475226045567417779263266879826537581291837764,3248480404358008888690196355398,21073590230905121007847030291816074586222343993189933212630942376108898625362395062032828528301226093806363965297963560966472,397739251164516792961964363,2991152096374000095274051377487,233962301535207383458027994200604154192,52093929536524157819220,81323296500722105592270481819167289188700912628562907713145580747397043454828241801718126811726286136664815409493,41378651200962255605637963526412630,41378651200962698327495732555651415,354245183993966258135752028319805184345,218001829662727834747198721987784579418,28559851264039846780347651235780956,289791500574969112473386972039515609437,34239015205649089571513020943800671,26611551483382321910427464744835424,34401432955729768821830085965388129,329669314608361218967827416766899296611,269408099157023010857464874322448136472502234062625126,362234832558000212017263669949102102888,3836087548218650282393803440915119821295819114,312389269503781738784198393634795231596,285803329829580036330057194135986018670,36997502145959058812132676432304495,36348603708474949693357746294888816,334986226591504509679803576414528870769,45369243023613559219927170394062798125391688209051499957042872427728946030923120985973574816462013121776008601815698995517818,186104251986539796595883853344057596284,186104251956814728543199351196382140797,3044678359854550427854932827253941686490254193209073716923777550152752495073584227390329076532812221764075316918366623762806227442047,200727545634048443732645679314963470721,2700651024622628291532537856485110651984258,181245383063859461870383145730450198027520330602886,334986226591506925170187458264700819847,2989209807968922211905000851186354768157064,206045106109543777319787973784808135051,42090562382725539981367819649301968653837912392487666903195491634758745745243445477409818291284581438930301327758,24015403000916416018380011912567183,26611551471292030570492455897831825,35374939035030409237454178627525010,1644360053834689409744334489852514943801747,2700651025758472939898859693068292361460117,34401432955731096933360196986870166,27098388731365660535821866189134231,2700646372324623240917706738804126041774490,2955855452973851297668693532277710564331790500247168107597188331507059307049845276967565449237847788723737038251498019185494535018911,1644360053833817841928238240636792017688992,42090562382725539981367819649301968653837912392487666903195491635124121154576171206960739499758800099023637289377,24016086405474498940258565040118179,372203474579310141894088338353777875365,36348544277681657600330298464147880,30830530399283615249872344632400297,2700651024622568841397317967286723029670314,24014927634359181999515119844039084,1484768754816580946557001452446784840379988163092191664,196739779833647096794409754901029820850,329668746621658105445370254809787537844,353584951580955029456525739244800514486,24014927625896258540359344638302648,36348603698803543172482704055736761,329669314667782341886993695853505943995,334986226650931677965451300636611844541,329669314529129430709572300759698512318,329669314667782341887047811617607129535,269408099157033899893044085076450046244453651451058625,42090562382725539981367819649301968653837912392487666903195491635124121154575506592962847041527200290314144291268,42090562382725539981367819649301968653837912392487666903195491635124121154568859398249099426075305925613837195717,2700651024622608484488219725413194954971590,24989711416483701102559725712349640,34401264547527393225527532158753225,36348613544294975356118543554845132,354245183993957794326849152608494524878,344805887039287623527365178567081727212240178319258967270977467471943645546491281715302207722329731971540505577232849,334985658654325046490110490913550375378,2744202515533941793456828929065437424785876,289791906767859638938543304787067804118,24014897915335315691232747059419608,36348603708474949819476128852613593,24014917721167018437698118224189914,3049095516376232303599166139747339716336092,1341088528850547207576482719799430839476078814772500959,36997412994933269685059215350307296,348267877318712142683245419468543039970,3307908780684068547398826662372,30830520495764333570149508827224549,334986226650931677965451300632585312745,2572472060214875917054794422607032945202311252959803433861401301904375260394634135396992184062391535736892645027944176106,34401432944848993723449451261204971,265862476172014913714006429475520649709,36997502145959058920225662143011311,344805887039287623527365178567081727212240178319258967270977467501878853011527462990430424610013894918125144087042545,346274602856122751956330644648507906546,365738202831122190608888528626193987218010595392343234360077583221197595597085844035382736163575953816655893442435575,1131140821460894692722139237871885484176340716671582826797232802410415567218726413701480512156559315409403,359053624936848659371366910,41946805990666102349782075314379263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2596305644378212190447908146636084405267656481933450290857654172301687138494491858698616123337717029075061370433461076795248662056569731664547431158028004842007796963778160552036648542641950589136113024091259999546725997007817683025090055040988625663364317531389659008259063011635334452563125796775354343365159039775805090868526153234689095653789553836175803411469431369541427727652799383291928516647566320472689094426276162027365926628838757068144244305287064444852682434659312378531626499138226535967992732306353565303540394230746794177824533190473323551932158712724787111493960165633225348711727288302608573492979965467924504567893240977979553810990812523136463824350941716063718290008900623598632299479315565099732908868003824728968701713705336057469264564073293354340825838039374178115818654889363881103914063423268161742764731137402305548328025346174137964131293606099965617736661770733900669611998571853348230474125487795701015995399008507120371638132701271411072327626969160816329657508703119293753621749108322347431234201604387074017341306752221955615676154986342547527194288709389341171249418400335682542343832405565459995091726338102127702395398188808875480599127316210295860276428671886238136123522195220428252669004609666635434479994132453661572730574574626859764571153629211614704085987327362254209636351599826830627262981672997000923721396086388502802868367145427635813319724728358701259433386109647386895890628821765474941353389412175389232745224107196771565511876398974014069191693260405134946298500489925546077699347159010046874000232482245995018702067820991153043685541236572351735363699961048972015732806169178961311701393274502831212123909336853383997353933529699910594083912041483072712400919264651360544619256779518274519908618926679734561031087068899994893621100184382788467936915343481935769681893604927110431015218733424387545581610942449896507832122801225267301147550067667026699321090505579587840621522209585412291966364330699929967610923969679948425974634100787722474270041945343281511552774248369585838208152017202159791235857241002562158644343953645498862235808299733139208924890420427661060939659196673856046897759131638684419078487707831511849082658687637514737758732442699084049036554187165820435556289700304988566194586897024646800163784063515763679175470399666264380703085627946295994551004233933263358263974466293085824957557270139648542410151025230585918544522089040356653216551736497472095234478585085770870646111244649188314717115112161457365032503210026364008677883079578282609155488936307658719532622716243813614497088318092280172366517466767617891372130868948045086656094309642049564383341895180645280255221384450030906032731918749926507894286651718372056725511491610675185921119316085101746851571676166435746039382690214739119169225069006638297172522227526603901420092233708966630764583923481918938835470308887358757685517441054332739221170787969220672413015542439515757811864758211803166838427850023768529790029984809023743327821542472222350826385482081038225024729306948609675437413216276744237139272918370499998007122699324505170183318265620672195600985975046308735750031305630270125609600779629537876837571268071961577817574725095593980114502828)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [41468604950067456088578,233962301257901561250849151631009782276,4199393671353677495840957209095,117846644352995261369529856553727149249611391598272017920010014290975625713722023584338674275965835791,42090562382725539981367819649301968653837912392487666903195491634027994975583972416072124284815655912290971130388,196739779833645886687998519554443844118,344805887039287623527365178567081727212240178319258967270977467474939724081425594285864746761683858415084053570099736,42090562382725539981367819649301968653837912392487666903195491634759102627950672010422802761753040859224451684889,344805887039287623527365178567081727212240178319258967270977467501878122260708795544317993091996403471778038876838427,206045106109574001498440136028421134877,233962301564954213651421278132505647646,204715715834672573900997489475398572575,233962301564954213651421278145392122400,40891804028902583452531050313161251,41378651200962255605637966210767396,36997412994932974555168432090946086,2700651025271695116663889076865795320355367,181245383063859461870531700954049100557894309812776,297767761500598626406902122195760192042,40242836246231619959596413208762924,181246185885242093130500462631230842541327963822637,28559851261621995177147189905332783,1414231471250312208556394758526427521338042331739797813562203294743327461436688629250447687860712386781325104856473847564427228977712,334986226650931673685770576366206196273,2700651024622628290324645054591385770302007,40891873363221060489669272447752761,28559851264043978941089957041674810,24015403025095670316473141196266044,24014927624687332720740317417151038,40242836246230291289558373325347401,2896650335486922270927977336381814061734474,2700650360657697179471860376453654129318476,1644360053833817841928238240636792016902733,30830530399281401352353118770600527,40242766921589419978316412020595281,26611551471292030678585444024490579,354244615838900884223001227105633671764,334985658634503496242735626774791330389,34401264547527393171484336630307414,35374939035030261663501588951112279,28559851265248772599962280142051929,351586728002387962581041538487933835867,334986226591506929155026502343768939100,7449854705543512685583000387499682169639771333270421865598893068779650898950978958804655207096451469452352095,10128661089019916211153889002593087239370576529529267990602176023904447834343064131463288501467431294042479202,42269383506330724898931301593291374,2814873565942712498890772699196012143680111,680954252218766777780537972660434217881041273727775666557829354505901928256100174570679691922170321395419181108796016,200727545010051708318298544116743772786,1238660052619038608249902079108879277037371230168392902584034006681133478383296120677469969196238889917045,359057019408000589192338050,36997581374121425610610668426500739,44645776712783470533311574538608767339622655005699918922525024215439900140602623292341286355568833961152785521295,13470597561009150779865771253335516076518251152,44645776712783470533311574538608767339622655005699918922525024212151164573900201228617210678371077495388048038551,26936109651121710621469832621759130,36997581370494795833821169830861468,344805887039287623527365178567081727212240178319258967270977467501878853011527462325005090719328634517094927123454621,44645776712783470533311574538608767339622655005699918922525024212151164622906843753551902247026402713619918854819,666178499895118848075699623483326396302444414117748217489681671325602756007823721103102514233995821855566608065469092,200732819238884918937041060379077352110,27422946905149826026989546490665648,21905774882800077508576728058010289,23853123972658047252902510973786802,36835133924360283479665662222244532,26936753379942138965160792841165496,4199325962653197797241613720249,26936753379942138965160789619940026,24016086405474351366305971874011835,42090562382725539981367819649301968653837912392487666903195491635124121154576171206960739499758836132220850248380,42090562382725539981367819649301968653837912392487666903195491635124121154576171206960739499463652193844284463805,42090562382725539981367819649301968653837912392487666903195491631104411788977571611107162884118489012894536145598,42090562382725539981367819649301968653837912392487666903195491635124121154574177364967062125949444388433216772799,5546268806876909395149768039106,5229169955971864506967905409732,5397655544949697129464526445253,5556111869978225804651614345926,5516497788721093635854842370759,5120204632899912386988392815304,5159816296010221388152397011657,5318272621038750063339484912330,297767761579826788921004325803598551758,28559851227771334232054041976773327,28559851261621995051026607250610896,3248480405686318590380841638609,2931508511032147689380639906514,34401432944849288853340232105466580,197398795728060430382278419822793562837,197398795817199366765743537970797976278,344805887039287623527365178567081727212240178319258967270977467501878122260708797538809063490768323413223738110483159,15577564092362419610404890259659480,20122091615089734420924066059524825,14604246111041340344061289684146906,15903310803448929840574241018223323,15577583899403343360427663064013532,2572459745434510512572475451482608122216931950733803208737106580406057472002097961718546461782075106279040034400704240349,265862476172011286936547585587996531423,181245115454917082018488752111769658049402578049760,21073600335058588283229938776870142291727775992396098004337425753783501789282278595971671635348726740199840108257259309603553,2572459744983535279278201939918954417263469725731193019119988082873983221957987731563204604303286130319299390148173732578,163707095806951563424863613256323665909032114625252,371650873900863858499898224263974810144320245846545382659405683693423044285541144702802849403248569600258957884704884455546919654,110356576607101796620902541725073395621210079107815,110356576607101798487359603907814437536325272083176,13731926382360396385415947527518626607452636124319827106539,48552154674371923909359,116206206309408002426250479883388933225595911947873399788195768685223476637218965228395982663176002288,43829788191502278695665,27422946905149825990960749471701746,26773830569670458164952863059581684,44461359499843887198057044671306485,38332637324683893274012446589422417577194178244471029194547420465485953253057528002019177588508380225068607838967,5538237673780952053213765917243993413253543447141135656437699123039438705625907739585090206765479374948962079206361111289,105262583033126436868710354741890553928132723007791325388053242,1604372926958157698836743419768482128931013011853155067,360820133009084643131682583866002527379002354572560729499611104562323786195536459938355749962036390194042517123558467290682989308,24941067957510336346879521753118299570362721296165226401047652944460221336165087964867160582130831005305176103181974051047751890747103997,26611363294734209913816903898602240,233962301257901561250759077438902246146,1617154738846321202071330260981826019498756,43242939167307185580800907216591622,621857556063540758631233069737407916127898194044647249106006865010096007077242789968999134001976916532649330582067981,2373971973440353332822661933343361325964046,27748455833810304666350919728012049,135574297362,26773880087272767395863820668869395,233962301564954217783582002856862948116,26611551472500956498200064340237077,3000315644748617390101678200307652347235299719998941914420614333643750498164479600924030075435974657247336918738303589932881470921497,54777975013817154391148479367697118313547538687249081318788963848865258267,2824649826625844211936175542821533509322671540791369459883847413554682269681930693243030412732901691078696031342070700828,34401264581377316174745946485431069,43242770778445114142980012639427358,5457334271140813603441873783344530041830988403433893967888580824383471719935324429530554866404837832182115983592284855071,36835133924360283479665671080614688,37159692092101738279995128829877027,36672854840491326939714692990802724,36672854840489556052283616873847589,36672854840491326993900825030859558,26936753379942138965162995085646631,1053712003611705592288799963523620009300319538963028776,2955838529610421396534743727030292704288787288658417496060814168574556457919954532344542793917076791956363919624685924178711038499625,329669314667792014031492556575431203627,12533438077971378875272421178090791512704129839,24015095994204524811236907124824880,11182440457154461119139640309647093620414983469255872322355,2700651025758552178941706838402279394417460,34401264526974473574346326309706550,26936278024267008336379222115621687,4516285765540217175348414257977,9809162813379557668365207738423880430771185112591521815354,2814859607020515796908202152946818590284603,24015403004543193477223899436587837,343610791872621557239770770623390915390,4516285765835365080527230212930,36997412993724048735553802916240195,329669233399488593970904145081876880196,2700650360008570948939381839642366060174149,348930787247542048228223717425398520646,343611846874858987872655140025574595401,42593842634030529289036857086286666,329669314667782341887047864394165263179,334986226650931673685770582966497188684,9171381261204932511828412091348095080017296630266249026382,334986226650931677965757549813882952527,26611551483382469574447648922147664,334986226591489999765774803113902611281,329669314667782341738987399898625219410,334986226650931677818183529049116908372,12163171762295429529488749734417515547544730357531376065369,816256639629020290432909235605494666645668139001774747040903240539,334986226650931676194527776991533079390,334986226591504511303081021705903938400,94766930785,329668746621656901094343174866144336738,297767761500598625373722320082319711077,1922051727291380289608230757603231918037877,26611551472500808888218682208197495,344805887039287623527365178567081727212240178319258967270977467474936800899744971556559611429019829411090963307273081,40323955981119270575576365307796347,612000741375087638703747183650846847910888768098483241833060839663074053768211514817630897009609763430333524207573892,3056648839110214905538074530931179107406981045615870009864726965118881079472550881702470577466774825272716023320648194951,9926833213547320583500207951424691967141364087567838629860658889598569410408272900531890523929077539311557513,366235503505414360105290362881137429622885489184729071875944773402536743902895070662385904391857809901563999110057939329840421771,9119521697984284746045127383604998936956770257942506587120677574776229043641135849962884104128099745005673357,68704889768535201986064597818635665707381624148831894268648334,3022576202095193611301178014678250896484271572912351593313534813460429282511208653934868010206575701450229580014210439658264519089040,1643333277851200350167818181110087466559919368892455826,2824649826625844211936175542821533509322671540791369459883847413530162341028121072999693921544779815577341502110145026963,2357306247030429951114795391894,2357312293725581489278889859993,38332820835930419923606215297018210170814550508271098056043004301859263064345872219256404084785210970171557125018,344805887039287623527365178567081727212240178319258967270977467474940454832244259736674771882702105898796778491321243,344805887039287623527365178567081727212240178319258967270977467474939724081425592955987674255369874853479890244705180,2941563158437869562961677032351,1393966071599688448204440797799331644775331,5659072542866445083675076955096152440835222135962745987327097414361730578645828851277175831177435992478873417810717023147,2297891170954439507351533886384,34401264525765547826800286557707185,46359122271161918125466230416147644126187949535011043625083879739073526966352119192513140242017158131146958324472928551410615,41731740593783494681239768634538272235254907564763315068180392403309149859323463758966453668548501617073401448487937885969336,112498021908509621698800235128068180631269600057280823090224058,44715231907040337173435,9266305609407649322788219920904332501167750417249276579039883260496992107710798877679365291527147788945169341,17201286002218911280770969779346366,7798466495174003555357294547910996859057948824181576659847826403289361467014168600514553417536667349550209984,225985960004830868458990729612585900993,353589089083546430226425327349546458050,904041075565377921906117698301859367216473538402982851,334986226591490000060922708293792308164,334985658654310536576153805993287621573,17201266187924727652883608269265864,42090562382725539981367819649301968653837912392487666903195491634027994926577994018307975875221587834281687882699,314022468287948720343602834780453484804608172806490292619037674220848663051220015803533113830438956019186724241513422,2824649826625844211936175542821533509322671540791369459883847413530162344316856579806438449159631843425571524809777585103,2297891166231496493352251136976,45600675622578395651028,42269215117471162128203851665415125,1393966071032206863320247137345871995476950,19807908104719673086824641419495843882110471498597716605601955212899364186919469588771532611876274187332996809339808700672702163760290777,3000315644748698096492182658937026373162904842285406100405316916696933331629829016106327349956897318124889307231918485883869741554650,329669233399488597660252964229349907421,289791500822561956476607513468725763038,15578673360389326224006584719940576,350923493178663382704348382329758358498,107677697782156332955455546982673157297491663838976164132887524,172635677632757455918756384022672706150943671653597690094727536239901535818147853425801874315534852143641180140124558665248250855,2941454345225658593522458631145,41378651200961074725771478679919594,371674506792985834515329652948308166827465210318828345180460808207480769893166748307545434948979663981442103214189153794583010283,904041075565377921905630841241999991822377204750490609,4287252295132774895420370395648557897637709899925020703576186826827166222927011244859095555833663254451926595095956134900,2700651025758472939902402098495965078395893,285804709538530755002259443099572313078,344805887039287623527365178567081727212240178319258967270977467474939724081425594949829667932743684209190479859915769,1649452885402646151897841417089859112917554127741709239270191170835902469568209735718709817644728280628345938279445664398448740302928416686054396,344805887039287623527365345629397518063544051677710385947904799212418729830503058832578535128356284371675525658287102,205712778838913311648423129355998101982504283548446366685403913215]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3395502275239876011724598594102092873581408745545780795127941527768204265972692844064217679528142135621173867192063625189881225068241625252722153388100686941798950832373953422459459677088690434704777996625260316168993646990905684754033245261148487344002402813552249641216550718620049844493634090872811649966801650000943185246350206228730918727623516896049964744054039486942649577012278493483344073545730716398096651457854708862172936456003774149287076816500513562131664243902195272395605347837477990317138711664097037911863237487254387421963002225797988032995326883911750895920286944503968697467818987222732360127725529008156326158190022424458219436791362967532714606515773992044868891455773488026320146247325589575722591890356882913536386672193187788347312732496864029852525232579998860227970568240919827733813318727655458845532745951357598131898589682059299300822521076248387318651787197004111256669461675662672088873209090166609488416657411071815943030316521196273578205514238161479335721047673990587764321194102235414738385633460052434256863276582824047895657881038311655314330291122550180612845545568108137815156265165839087338440169289202420967349555852712570210812344676206124639012421290048890353245145667744637738409661379804959981632028217673504108639386598558080818113242594249011314509767333656584319945829738365346810269964863626430648836951635662571365254051667653104202537839577427801467935960375151235758657197336691899733427090858635715971663104486603098890061120478688338184964180404580661958090130928699469594461199302773217529675125516813519580190085519724516955092171977111120084238027051717346571191596877502247575143481188844702951818326361400873551906297982580449659221341464331654347355503384114077994177772311383664817130511718839894929096629885421695056304102861937214554766804965350883069849428419785388317740943858299657713558084316481448344346508139307308908917900890873954552793645281679154630089831928381934489777210787869743535735942054030388569683943086676762710300969808521212384532667907436955327601323067124337225232868018717506104961623471657854119448506108925502867361779018099089168691513843172592092436781840359089744325193729704348925305430627234082468870666212107520894530112264563806796587372830529260326568318668177863097082514384561146055944718213836588227841285377247902229365514614406294332194993799272532924232276831327782873585631744759710418946566513237529837346400195703087957922788008703521214378951634390138495422123253759996104006911800016967675760728145497550409391823750395019082165219661288351284155156977602208835129967326032459848392517683347994122068875520481778979226973110869712163749809299777818356656647387660567029596277049583415475117466309468574273748796200352698765112454050457641516103526338677433847497126108376402058447974888552207400615009731646044372905353284821353993788215634216911652763294737860055219287656158454030315345005565146394199995078400905466046328098222499702241580965839584473586633527971281336139416770691571660187776731253854008138414297014704685762976741231660363476818044922589581509197434817468642237101307959784378164974879589102364047240539146914770564215028466765542978394118097311236926157824536585483443489977933256055273674026761054836932769991024202644134009761119858721809373187299307707370173347119939104150490050422134543003380537210205802827469097698750994452537791386409431181338173383180988841531259165833921461630436853637695331529591470002757618180244792506362595791377822017538773500656488680748715277608890997871793210021822734533973774353061860273190814030043687822144100012622746684953861312012642372842648426490162117621311049098321604201235771643729505871651474456139157633791584627220895372261642037668946319693277518288750081151083247618932517663923555416749980750466033571615164465088452337197742627868605854663868761425826156575446164814173073295398886839819311917781616569365409232049760919667994064092767325604450150124460)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [122767958483757038199367986564741797321655420240553037097473080504453335634817092998066522194245164035,73524821064174516113362475346274931413321849449878716512934919,25111423198109535113332885581654124277511383157483258131880972,3268295909090913988742438034448,44461359549411616743750903688961041,4496472679249391230081975819282,552514816676287322310941715,676029001591032737643470409800540623842663844365175588620847854238319823273682393434407216491935329157255827267099668,3248457433439234608620227501077,28559851264043978941072362708147224,3288099322646693184499247094809,40242826352383154955394987140324378,40891873363216485354799449295821851,45367538317976545227038357454098487566445342510564621796156906546161918279497652173775356426357585203875571506435393513954333,5094206615452086753081026444645785184967640083589271858908739307044553003157131808499202444658332644659761100300925115422,4549891071638355204385110300131858758770990111,12848960464113831284714535611809212740503681601742701698080,110356576607101797107680383093341082296983585299489,366249468353112560606955890983523727188659854108064038433354191293391339965399218377931716391299995097197870543774635597748083746,5278679097571677947133996211239,9119521697984451632257508927148677865398547671963784636937618776475468089276314985741228785395500982242221096,373126078992946155461190738639059949634641240919906007063565303359238413021551621301571095600338075422396101064498217,13144250228509732085025277803941118475626628276869793127466,24578763327041956065562984602002190245949538424721044640060223861609601805095197877730900010531199494994668630733112326065711129231989803,14604483842678171126063670352780334,41378651200962255659681159054859311,15746111981151217004351306873393275298763611189,539746387153924150805006531880291308184850249113023757987965148218,12533438077971378964404104006638171305441074236,13731926382360396385415947527508707368446312877937839840317,980554908393378670689491459136,221333661930451980075280025108867750979,13143681514011552953858130199951982725437948920181880724551,3258340395667877285907342203976,194748884720298308927348689736665649560902680288329,341258444614200913996833975057638725687079334980983882,8762912169371864912962428359253068,44706482349185545039395833314101247254367335776281270223075378683488945472612848895433032526954388183108024866348655859309645,336450965674720701102906669303467729873156667601428554244113762242778700518655516056064111842811164649358096257538850703659867219,552897732080495919885328652019135217302886463549480634084809615853082964965454728278345437675627493519114433114250328,44542469366282470133262180394638425,8032388858218151860399957738626139,2606584363599895383829113132172756452496283515286872002711275280462026255879811618884626959389175764905135387158015884245521032911964,227315350190570389196951915093632982110,36541956938209240966662420811063165305217582472287,343615579006593158382684746884321713248,26936278010966315509361283783072865,27098339224645602340967028900699235,22554980417666104367175560438422628,233962301564954213651421284744607833189,42090562382725539981367819649301968653838354292983361598484388063142800399806856902660593318394811269778765880422,360820133009084643131682583866002527379002354572560729499611104562323786367181949749089696523080663080610830032184188289622842471,24015393153007870083274670648597609,334986226591504507170974276417211866222,285804709201811064316636008327815830639,26611551471291883068604057329114224,3288099321908715335158465961074,35537307324328882912408855878769780,5051103673118555361937637219455,1252389994361083297980709390106840874982802,42090562382725539981367819649301968653837912392487666903195491634758745794249424037433243530387160813696947690900,69726994908579253976462079418165005950466964641255227467100460995810296641660277639946855048141708693,13732668690003615864693781575792508071997690160757914475927,314020965092253102266740626332556056565490178209444598219653273498577383806666846834018903073330943002290989970857373,3307908780684068553995091123614,297767842709465203823068113952579788192,30830530399282434243902862874025378,13738239137268529531071750836051649342720482725,278644593320595867425281739901218278747926050733860478624069801983688388484519,27423036036831769076487460338376107,28502225811452361162832354720013255841776448675247,334986226650931677818183599426451021232,68704889768535201986064597818635665702545920870373377569824177,1017796326450663813898155357799849828476367701811502516,26936753373896624423361110571654582,26936753373896624423361109497650616,329669233478722805394613746869342838201,506646052782286946726517082553632365956100771325606827437520147064906837401020,334986145461862468295627003542128827839,1390248558371206615155128049439490375768569948366359998866050580390977833499413091549724588624191592668001638406606840352141205093817832014192067,40242836246230291163457577316523461,2700651025758472938690081951870983779818950,1119553376611930238258924976790311678721527968246209991,13070103765463135331502226614322835946057890073998031691209,2700650360008570947729570576312198826991050,26611551472500956498200073198607820,112498021908509621475820009055347863115289884623480265897680335,289791501060241607873256039778228805073,28559851227771629343926026264124884,26611551471292030678585439728967125,24015403000916268444427422236155350,220665883688493256400344882080453664215,157122042458276219389644197618868129074273234361816,104211184899230008308542979273548481610275155581514049941742599328890158525436351162165132217865715522265672767435382925829532157631315156441,26936109651121710567420040023547356,2572472060214875917054794422607042892334839293802829189371034707574747410843202882865547820369289159734744875360506191325,26611521761939866039092088924282335,297767761579879982395081247595557199329,233962301257905187880734042928320617955,2700651024622568840187506703956555796487652,61846441990025262051561823238542164794096663125356203369710350406073621990,181245115449477881303185212725553022899297581440488,34401432941222658986463332766326249,334986145461851585454241032296264900074,2700650360008323352466977630651960259943915,12163171762661072547789779237727159996821902635669042666988,1484759985806680731905747628988131621336072204945104365,898207368274403054822465316471079478309168801163335636004533045819025308783918644374903228770400560324079,27098388727738292781167619959365104,354245508532341465924518042068999904753,30830530399281401442425111318011378,26611551472499923282298785941790196,28559851380100857624096555494546933,898207368274403054822465375762057253376256033309741756739699548139597528520338208820832897637533788249591,1625056776255483308249851775487359782921060886694197660596010803027612330412478634556708383587889912432454338426257859403112643035691043455606271]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5884137161351769729093379443032341789978138610112653392331324057170056664830913943298289560380036155030122109174690003423619798361160893402986961632495675576482538613555172916468521043258342103375611461112906778604290215602021995082947213071876909947646592815667810254876482870311597366621898019743450369863571753824349846577788948790849950762489351850701979417567123730970183044263443118745336708518151774452485267661953028462638847001746139783421760852382032272851261732918114041490078619986043206456092171795852335870874739268881142693310103311278487394981770435699680996776725688937552092764141660085462497240437416019404505533958332559413712799211998636121901607094020672299351229115795655376618233176776177373549311778139153299917377979354099415904545888520426831272034513972360095992393285352989743295459050616332404115081250628333139668744382472774536685814115050109919360339000379576644982397440749807858302836415787962394355656775319253371346758643863226299660810456003566763814684303903034969984014790741542145579279038192354895169255550350524344190276749496570561583361647987417460956066206757914436845200325631705759412890932490352595687566270304683607428742517941785284239688778872369955725221462096659878243999712718493725292680791773605612438988104717228693118560941557358893392742916281205168130519435635007277957843074454024389368425807465280543993930182496358322272873425812931269064277978098623297832259357187986127811301252052342694551197705543666780204424070881015148089398847809421793369408391825971212068937026906163151478366959451204378034185597050549717855523909254629063397632427031184155811140346187763609947771632849380307405276699028928071265448385041996198893586292926852822873668055958708511514654317458460171360451590133061068842955124609935783684548421242840493529730529536922691418207619030470039424208017778010502147911407046946629998377060404675224618824829081147838891294054201191903010381493358856563809672408380627339108876728787435414209238759752083638501394718729673657047601612140378218777955574385706847870919537795046597245894556869172622859855037030536495380881307299270131134225856838978300014532535087203600942310082484568118547162720085081402533474909661755945002596423597748762000908511106298035821389480883719791507723380501243448267315199043024323344569913491324378860692447008189197250602920305063319931593443016997202169899422095027067453191942212744250171545311706035340203613927072850303042512157912557041407182025890330902151737284746319841793714926993467829386357032959380901124547305689545091409882227507679124562763009491766507855654264288067744918621854382473290832752550443152463034571239204831897822347438483203075713995146808856445687229888442942993626467292660487876753071735209230446019584660928866768542186607962914251992571738794740653962619433467200984333060586253835028652646513970770764441395421182335234695899762163683029887179433753175924956066618027846405378361351325992208753112642743964919814207022496554660863879023281349135006596461619993908776796635520493302548242394959370938281475166119554963031060034439317519146627509847505087684592017104127375214358630069371715592396485964546771093615265489852682397613434469108992418327098526147475015521856101320194956444563334335791971331690812081626008584082249639641750121787874007149597078)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [362234426592839871549864998254004542980,75910346199162690262601693083179677258992003604100275425593328434424816398470987981053219105912353300961837555205,61846441990025262051561825065642278804725243093669513536267824894775303693,90196680919184783578738283906226923728582949303679581999767060,1508709613137665801482099936108461378678161753276816950,233962301564954213651421278145123622455,13731926384918024299751670402807615764197448938243934133875,3268310416200443119517873315445,5449923915134700992835886778052006938088020498068684289288272388288986912096734461286620134849680823617167061,2996127357291939534872964607322384229114823097473262103243567267860773806945001636225736776344393066505894776045029138178,5094257099272672698776187351596205891809808720219827001480031881011681450441470355398890466300524257781655701408180182795,295162236325282949879235551013992639403832026584866349179234249106646920839995470418470264769146410019184621887809226588836437805,612007054514442138828163309728288177679095235293208601885855652422532116512361048742376820185195113965645679340658597,2996127357592552985468014592882199089440402535498576663582993027175368190357877193401011288593206929353555213133929357259,201066786039711611897825204021309072281105163173790262249015142382734512820513618351384921301934030484998559797007293988210843617,24544275313398194056953975544890974940695777570804340028071878877816828428220501015905524735004622166102772705242926136008680,59952859627662983879065385698462507964393886975772354028549589502345856297050034635669136284807294315006689383288551375602987020627966108945658646040441160021942271]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 490215073564440561909176178278154964969435035398125143015102386302708253282383815380239459899553973223594395172779939567055297515277742056866016053611033755886573303962854243580783010348872363972235381637166387590463271226715161077718847123869180724005886390623538617939409226363132998392590690284337673589412663638101425535735581176445599868221821396786333238741923232042375361207739161636470063023516215128133378983278203992957651892301382877001658340618673456627570777859803890374568752916683450981654739109351443068981269900537838244013477848250912076829418318238436680539032215490155943693646933197115082163961604205627716830672296067444236510179943493970758776222869603258522924183999263554551677025765506248994781198979588206099374223968733430951309610174927162679179124119708029188707205992744179763906475199458093639157608390419995738013189815748959928110299683591587668156788108005647587565742753682153070431530385762489615499753919116489788081923144575997852066975360372252605725856849359578723616872904947527224762231351193010180062736747446351282157306912409407874847556058202460107082838781556787121206624218009306624801966150294268318884221662952106284133222092853849081309509299637317700002678743761918317475789041899424388046902702941983771627660525956269229450475068481234491326390636605962578862840163673488723909126556883067815931784739513063414001312383933298699246396530915015015450694410083021766799608116236498243872539766713011731727155837403715999651167345586713741704086014153800113824211909403719924126043109339358444405362524373635284071157925778366562582957041044253077387717420004966118232872159426299863831082838837588190204960194715044179322399430331302615670588601585789645199791014710305369939684968016007553194448253206912759619259360042249259688627760518998180784136129892455936753707792515660927838004333083695605448047038316490555478554771075021475561375221742773179229499859158920585300433385088434258342377522208350294494917533898019007346462477080222655313637178376964283640052849945002022300442746470931997566647352386287211279589742640322242182486408452969443227146675589717197180569474955712312203977808088032715298094742682727236482884903524142615518299264644310361781634314631507699837485889132389862092500609970945722204214107998659655216961785827872792672404622819848899425844220821344896224119272481414106255306392455731103419666099602756741349816133150628853990896535286466798144355324367377289816161190858993297487348211660579350634794344178175676410500388611120200980350094001881700610854580907750506794836880970627814512447135780612979722355226253308309641458402470852811195091535944299593227717614306552190034086675696764387097186978802514746844418477426288488357067738246161470445276221553036835961346324888899844229255920011969733957185013242397025)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5449923915134700992835886778052006938088020498068684289288272388288986908109050473931872516138259642776133729,218001829652820687655492902081750343781,334986226650931676194527796782742380697,26611551483380846044780974320132315,5449923915134700992835886778052006938088020498068684289288272388288986906778767604664964011307718426061021618,26936278010965872715445920715907507,5449923915134700992835886778052006938088020498068684289288272388288986906779497959593298216507669426475213242,2996127357291939534872964707471224948755704657837673673480963924646861229554679160499418969157666043251565694197442912715,12358933099671671142337433285972583403704229270482453701080,208793874104467356185267187839064702588011277664282285363195854211060688023280234272267369216501977268625064893445349124366066886359537263103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 24275567605223074200550380340042335351315328250580608312152392547837884731438664651826262581484936454408557872019028200732184199950012872897368533522657024233685825400704258199295373049944676729514205828076989010248343262892447985478583971777219837780095973679260296657484115824898200708385938172551364625141368900888872802411830039070664005133296886949821438757646307906274257242946935422034084763398976933875763849531529294415927631936376489774043873254861717138061195787796403416444096650351830069617111667788914071799262918504989575701373033624830988394048030204196863603345496564303917466188493762770886799747497115664932541479465991409519887159155827167874055294117899448716124929837887956856179380080865184678901993427793193890760500995844586481373893912940189568823576432094229453607067516252033371552313011469304953667372523269252416602310768412237722096145492711022809885892879234322414722720209239506470700825916211129213257404596098960638758061548810519133388303535399945948034532122874570856550738938646942576727493690390939293819986438232037527598570216102891936102157820974575791634903536404047763838204357805760371449719951554314002294955948838403517531595034035802269917991488189800418328798219249695128395393539139403283419046040040408558107710507002480115266244388132041932207616415396422297759367223908123555072680923126381009802891494828228999945109525241055851795306162096591360111631640597833404681361703818551446675705940861869650006669756034968493031032406441407571724705469257110546889035287510093339471801204874867020777256145706615506664389086995165774322698879551606947578111847057727598035581762201966180109852588470048708972653988450080125030069159561549322197562407033889673567763998727728338026162389213725112451118887087862442143692934134776739260456460189176111209495492122453283302339386026863071645789681255260503457029832021528347037626329316405873669605544008175467038237447654513074347300808473651836630694134677890080730983483209480954957610509986936437609771732143076298163939016700719051079021822254805648827929257416233880539382104944541197763463325994532441986390849347095851393056036859478277896660072020624554569721060820664195190237300108082444359275083451968824999260348441503882656741752440395915573935449915580325472033378490394823731798765954629698978948632906235872364985055495353436796934475403410578962446587069056369474504738327249934589237089221910016397907418921435604360493889482651196754742753559620112042792146229815746053477825059459023246723944969185865085494067596953776033868010628599310009108643370325426111309518862491096928980690765619211521153107965263125272527491558522426858677839862674083634708056095437321825225827931854391661479776313531337394021731813737882089561086666244000)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28559851227770596326262297649488466,80356661767205336419247791762621884832238187176470805066392148,204715715834672573900997509266607874645,26936109645076196025629157068284503,225985960004830868458990729612585247331,5051103673118609405130481050213,353595011656118440685056017081438380646,2700650360657697224210527417536525614097001,3248480405686282557185776165485,2572472060214820864114265647016114377161358413055940405770179445294270819955916437367375528829778302154576102176675963503,2572472060214820864114265647016114377161358413055940405770180450170025826152583930116310288501277385286997418137507439216,314022468287942000013948443239271774555829884406242725313742730733645730731516591037609616315468024804059479789380209,2572472060214820864114265647016114377161358413055940405770180450170025826152227101856921486925669614916924746290715271794,2572472060214820864114265647016114377161358413055940405770179445294270819956228658691849398404275708604233318541918577267,314022468287942000013948443239271774555829884406242725313742608068148293407075689255167180947408231242387708562219636,2572472060214820864114265647016114377161358413055940405770180450170025826152583968229264936190434428427433167309427024501,1674865130926604931409516392331055538666055608282340905388121696564168117356555328093719915462931749401073445178047930297480630084214,2572472060214820864114265647016114377161358413055940405770180450170025826152539355850496747472015401950991565558321881719,314022468287942000013948443239271774555829884406242725313742608068151582187183990383872112073294759389700411457905272,314022468287942000013948443239271774555829884406242725313742730733645730731511151837137711605727012905467538734948985,1674865130926604931409516392331055538666055608282340905388121696564158243324335645853462258357088255894207766224380244776475735204474,314022468287942000013948443239271774555829884406242725313742730733645730731511146519738821872885800866109050845241979,2572472060214820864114265647016114377161358413055940405770179445294270819590496426544252575733677067144218511839672246908,2572472060214820864114265647016114377161358413055940405770179445294270818859790209369198340137394551435985690312728224381,2572472060214820864114265647016114377161358413055940405770179445294270819955916437367375528790158175973197955053872325246,2572472060214820864114265647016114377161358413055940405770179445294270819590541028034649636979960138580763808562415772287,2572472060214820864114265647016114377161358413055940405770180450170025826152539323181395356460546895185203815533959553664,2572472060214820864114265647016114377161358413055940405770179445294270819955871835876978305284598275323289266753386947201,1674865130926604931409516392331055538666055608282340920211318701726641921957117237499809023222393967525902797277968954570099765912194,21073691117279812518824064180356008977705848119754263804069310015850887260384552730630237682772453728659765904626921198690947,1674865130926604931409516392331055538666055608282340905388121696564168116351679573089715589596488867989364153356739791998310278079108,2572472060214820864114265647016114377161358413055940405770180450170025829441319453257937250648954206262260647240688312967,2572472060214820864114265647016114377161358413055940405770180249302770293778799487371048745836140192941746755438156817032,2572472060214820864114265647016114377161358413055940405770180450170025826152450120200601233967980752312113222087935632010,200727544703075223114788996453923889805,2572472060214820864114265647016114377161358413055940405770180450170025829441319464146972992118985037090248085057271079566,285804709538522292521522140701791822480,26936109651122743585088175274861202,993848158881966852062395955315699653169722545519305364,40242766921589419978246026095534741,2572472060214820864114265647016114377161358413055940405770180450268171394936009575024527488002267601311346868189262881431,27423036036832654574369339227611800,41378651200962255659681161739215514,329669233399480131637884917059992167068,1307705524235362103491457352333503247477071118604857828405319833854626,2700651025758472938690081447459029421302436,345251025504492777238426105574967000230080099608845518146378812200054515131333295197655002990772405196878651567605832749758390949,993837928415444603526005577837631785334039746735973034,1508731535617624273299908129223384502210182256942129839,1400961865891750084465633453931906459156453945992716980,1595382863628683746732840535666752228087485845148377785,289791906470754029510015992413751485114,980516218044207988565208048316,23418227116108110272189457388782311002565878468,2490030020998205215137819773542156620901101527509357554928069375433833310502222567230536989889646692021499376731722896640137198936786,314022468287942000013948443239271774555829884406242725313742730733645730731516591037609556888300181806124437581439700,1595389806252153703421801825166832420255186735115379418,20027463154352343104185018893563914508457419498,1921983935365441812475122746504782826021612,19180029380990734464953116371428733041744716525,2444758020084025206276018839723271855186677,2444823141139631960804042198555007243100949,109644454135058966653132973202036069129536403655193762478918456865993617639620837458725443132106842902,109644454135058966653132980439704254562531254041592695761198685812695160964683434623029407765854528279,1069691426925276478632840241945,329669233478722801114410671000509653786,5159836853800137316764074812187,3307908781126934531351048037148,28559851227771186676115851883586333,28559851264043978941092154455794462,285804709201811064169026026941120455456,26611551471291587848570910898627361,200727545010089185018760643022959125282,344805887039287623527365178567081727212240178319258967270977467501878122260708797538159986769370212827488628492051235,1674865130926604931409516392331055538666055608282340905388121696564168116351679573087522935716187245619932135390499621726171928044324,4460688102808745235149595802857950492928090918,3479275611749555806009808925782865945187951400,41657524977319447509379147341180510025884494832425,1676260544721728074391595157166590254883226663133913898,1676260545033900396875156731832351840745925584327811884,13731926387110321368124134350590634615138937980970755171117,2795023687186150157259340856621335262221961145609245279235470863001087280319924725894435401833425264143598051264067399810018072175407,5120215518397971807012783366962,5013510073344717936261097629419978408115300880147684084493905460089031763923918225492726338316652278453839758538867581747,154207973622649109478481197839203607348,1604522732972379404910312231926406063919266147078841141,566288350998260233578997824551878238839606,195846304571209691234776208689040940844425784271671,539746387423667312336533672536162762918607707192265370283100185400,34014232583082358616608751840467900200392389016911309017167114818950374201,7549206365990832622698693849949424204227066399289010705830261705679674,23487390510272965189863296803944153299180104108002438067448699471549270845940610821546163965598982945811986866579680878059150205765395259,368966821544823438879464935434429000656037426537702775335634357902922117569168251827517158379544475976273057699530873034988692285,37104338720412917437040366398114419943135776131020240907742207719089561471179003525822283134001033372285600178039147141899072,45191318265603970248975685356004162,1921986594145951935965295767297415696196423,303958742797622620395823421426413817623642468496280660225028868396849373359148917144527120798835694221650018201103805521340769119,40891873363220765341768491141440352,34401432955731096933360189470581601,164064978127783300044405786698584719011686609494892,167103086035080281333994918979799830804647556184167179268923765239829024643444468893496019646055709766532011466204114440413823894452516791191,8337787506284908529897628909186736969838227708475105977240,3288119874385482509203531801497,218668147472155055475162881373266617244,122767958524504720980268514343769067486432358429537713636774940647958817968761593623531276666530800562,38875219172283410697925764827589414564400632748957495109511780274188428211,67492398958007320174220451732036592811820586129565137397713821709293361621728079140564180582906398811443737764798,37104338720412917437040371866308026316297837970617698125500889052245904400902604436204738405920167406292359462671188632904686,27259970256908862553322905696660020612978439256693846794802920265178123829828844102655]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 869700765870481882407264227656008934319312286009095153320045260213210023446439072952215832812882691391586522423441362580665241411803796573634359717853548274508255923330749628909783790021886289368789325746209586866694571853079661149358435605301060967385727387494838377547728317966014385743307073672502541750139379772068593375772631519843664104667336039455451141651597380686717585455826305168074970413823162077530754622701613219479291238030323135091109962326503596100611070945363885981974382756578411223738141784317167539456901304028936025210681039275731329954457299268968832129086828165597663757115119365839531156117924051716829136447810408368056738406772163843584201599266645778383889718957192364994110947421632420575368634495916336907682942570850264424375523687936472879817803915075702462105743111655408685425133645278618902716354792811466029730639159443543161330832565527409103828191872987502731130974483832204180541395686376956284980222813667125196709832415763961892790540298161407720498031651964910946413695940352316518404898661944953705948074152666273243961795383786614539421414148330748795817964862827334276161513527635310710776534469227129926166643275328818337029361928460149723837730031794852207249300643259089452634731284280320102682508163198214570597679403939528513250352727120250354952460316344227141947589544692831894791727361937394990933898357960842468190857240968524435234817945073940392256494632814048053898669612293481381413859632110364535055547872706397485650825986263348020605209754396026969038564940377782332298629295634559937211921318812861957510132134475306327285079871408989388597435708418982814221673746208376463508420170508081957640355540333467426387425297350351012441573878532904427007635388845476317286122894878454150291187307377003032645685797854362036238738528974496673824467740879179153012870333984295829780163220025471529633398997766391475475606841027333354926723782915968160976962742398505532674386644568831622765176185879672652223687508664101171374720203448439895836550985065490740349653869500495654293792898626596001842087779756425144127646798498873558981171775330730287852573033475649262822191494498228243927556106947173229631338730383245888975013005163139444486355793143651394332426705562003427987328901941685191379744221393745499644310287805635322489271602971169456683562563873740356199580315105270045261372698407015272421285928711822687136748903609015254785764353660713936272665819036313917347434206226127578671998164818428415655820588509142074240335425227496028761298195932502384523642939502945887387773188492502387262954958816983269759479311497108698612894858015125923276769529493100617033320830723428805720689395333884678394138970976892457642474462973397340346405844812108096596304059591452974840727398778044338972613610400215283900565945732451199001646204339626043385468232004102517842501171646444325788342286108354860190371019374515229917518008320091748590808797999139083842214816103901248409571950263946912348979617730659495304618502649369412116631224031862010431166930778384891410128174382630270818275291959484419465530124223109090753930957437317388942011088975627378831181660766738905442070880647021070527621766883073593963519614320185690759196304171244575630855383749994565474006971288804860068133099394598554446542225882193751245404206012985675135085509)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [40891873363220617461566728757322788,1921983935365441807634401953642822892627312,3495992240590191189818653910385,344805887039287623527365178567081727212240178319258967270977467442007341241499801428937818245325604678493477586183540,220665883965799078755151702838503384513,200727545010118201452094737159212541378,233962301564954217783582029248094807491,7549601288490881183229756042794174731507280887783045409517423568528836,1365025001596120947447919247642549149613326131570156998,921582188536484519437226101223378302904125702839673271658860783047,493794722785904201066910018527169546421122542899314315445478354822136729974000569181814270287853860140137215974024650,36997412994932236667391087615387083,26287042835661618239920800406808012,121319355060043456867103959883122723962839407633869,315254382391991764118155979986842497611865043720297450694328833411904928414014592838422699341405863442963136065414606,2582563900555196531655933788060364371625762748849704935636061400329884793750245409574761952320229602868662379498182911439,315254382391991764118155979987837022667878852896541282724253298622174175565181847514583549056916573755470377490949584,315254382391991764118155979984355760035246046037806982639658168456420582314548665235324090781866546455402212038387153,314022468434757268685624776090906611618120846208350115263899344317005455331244346614758406931774391752566640478365138,314022468434757268685624776090907097307579602276971220781808665911681715737902361392462509448078915657657509956658643,2582563900555196531655933788048140166414101790303471606510379359491980615731071388959695987729076604627753550214917629396,315254382391991764118155979986345235106093838768528910331799216521719904643379217243166064046852597465729083528816085,38332820853852205650100680674734539668364880620736939273854807830182592480257068275320820950996436320423940040150,4679299418448537588337302637554879439110665227612383811791115241545856961147377922262856033406153975052477911,38332820853852205650100680675280959758465634051352080586407165858832385059414594121649484342947762189279686665688,287035792668948325071244798342476577948431929017763850730299140455230042247400024567066540993244203736055808036318694224678725081,610769428864950359577380734418328056186303416673386549805732680327393176884528540137109999742219641244701398770230746,38332820835930419923659185693647894455017535772482729251147087298560519589601050691401886141146459782152684938715,38332820835930419923659182211838849135566629218471748238034417509300584745710890145008510971987111351077212104156,2582563900555343346924604796779103776377005970715418608771450949173699384207951812036626673123572183603079629544592877021,38332820853852205983860892670983635782624877608196461084342885411111981558642078123060280935899610828757836867038,2824649826625844211936175542821533509322671540791369459883847413481122483720412640421262558146000752529529288017389397471,2572472060214820864114265647016114377161358413055940405770179445294270819956228658691849398364655581389801456902175040992,94907376608269882358288021712311992393269781377578694617416494805388359962016995369371328295491433221489081703714918227970382269776845186530,46360826976798932118346083555922937000908432934982191430885908858712355815808186254157606625174421614373395990686799428167139,34401264526974473646414918148335077,49455591922304280984029230800833329571688052865864158017733556121849128706341561845765557795718409017429321688560,38332784139955571652512275048246128347638535908876671347275471566198706018527800515699985778033404666961706722804,3318908592353563374443675498170583154346493465900998970190562598947974931873382167856241159080819039745048043021536437755,1655305899576469101110047379603762057644789948038456830,338973829469033928834977155306922812927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 141554835103633896023789806979413855722267911917330184355394675004385754643600534637483453815060628106993400307574241141245322739033016407104583899278649315355995873683757861126000622281050972381351939764942676392801533672999097167675896672531668112299130420781707629849123479012010165751460435123393361646191787875549224575733868722908284499425183174719716333401533793860935732892595692722453628533920841963258883405209093105611844590173320574347613623529933702426620090482951922630718093507378171615256567778807480228160022225890290990777016999151799123377630088615906064617767898733574078772030735656393423330279014839714318975722963087852337188840474471593024895272892430531644539342097245563203588224578234494035077370823397328734659953493108799031612923047722071175120845921258510546148772546342328851694380026488078960305702557393837069415894686867547503437511780986116827075460334133730214436560559249113465226053777516199579028504456099935991039870826917460211109236662754578475106255508501694672918619783311134886088158642496991755853176700135297855915395085429283734933677053687609484795238608897767562598795167813961186753983619362355921315551587415855735660962628866560762638667486671409003501198826395612061418467418516672743961780030473382856371739666988193374120475041977868832709262179851174917256946106920841686746809970887261981430834758553379073557513433613487624078510484359019731904018598844580570805124821774710594890902536525176908746909820578071004386856019138368813891356275025910110855045192608540117990292808513505991700494368719530773796722199644074834992586234963902884038708607198056306936847901244833226778956145434193621238643236054451552245548991026461696880567933545820470403569236685116325262422565305781346403427190397924646786190227584169663460931818440044494546322502450692248593153131212780870739190759724858338456633072532448972869204584669860112331428590650702842138325936804808288012871067969639088391731516126328666336108562711940647601354460250708688691555152080953892700596205773849606897553911745929715193150584012259948490949866295865049607044387237205484071643418259297301505001277614725911530998481139054887530014499187781676419699745737954518977211111207101847655756367602597698558955214076518936842036061179719892036166732717078171174500293964066520818934623734827251445633621028225509906871342672835566937347604904485882910648355730851955549480381448308811719554959154232852873777826420255447963592559977276987639775947323996140016543345695685744867487820708442220920185251964897771740086786120161120534355476166836018561702880512838030417938074775116909025274110330856459248941385260476321247062240900473848186313045825951473913856097785225090735626560065171862564176197187678255484149859384079362426693530050921548248128634158416363120333899919492112440171344807371529584635698694591569196029221895168904280364430372722523924054280613487228488674106501237757)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [344805887039287623527365178567081727212240178319258967270977467474936800899744970891134277538334569010060746343687829,6037059560828159299808256927249341194931941135295764256965095131172039163058150070459222966103861602233198238,6037059560828159299808256927256762744814103470929432799290379143449165866044288506759999748266483278447486945,612000741375087638703747269216305958021887314471152842345447443855529037549689918811997771665343010185879381287741411,41070674530691783643477205482894500172923042944282901188021506922410567250381444521826840164865572896004251143484688058918885,49455591922304280984029230800833329571688052865864158017733556125137864224037341222295665075047476873384178067439,405140209027516669821167458720426635851268529077159182481273291777130114474132564744505190137205288814378205713639423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14248815382193524683836173697979512912049019424360174024650421081845043195247806735783533983378503993200571675662527348890288379680450043433105375343509297376100048689485578903051348750123466325566170592748876112940153474379750263920323444731662957011418119990301637782269565145303231378149297136464582213530621233387637961342412021994979741778677963815940278933751386119654338049766000924826906933440460620825785079259179778557316066997877308269102606588437138463291842508513213282211747479996252567850968588803157140298160964680721483917382347681142664181068961935792976055426979223903673929248986174079376969037652291267312233139166820724528905960509532553187224272543587548714825496484435445911673733172344679663592984280282240824905329577572154727681851176070747430057781689344663201160135344254341513530785471618865942037287102127154056411530875207100535606610070240756484891093466031293116366214001734813992249839998353263279724731863481147681737356876203985519505905118090033904842982749745093406513431183201597633753485410778570900438906125600290698023860122065988086790498103525767026710839355968480742706966383648631880955102474234633343939972091941933279462018847685583802265410662101668871884797108219221507852200160401504240293215533536925587569090194492568840061626290639106932096545252316087843549101734043545782427705624436772178764234004858063374569175066021030734445120393891040988142895185721029248143333060917748506405359687849627367868752555031668176501973086229219297067898638962494537274822569009635315897672629191766795389799685276669893891707597313984372864476383983030730419054411667827761466313835376860511085612103074948957854727460210790990180874237580836008784544895773947636784796104057939483511695451968731645242826587707107457276228972290193472108106924392705627963676501142087851264650211068220330612523546928288007138844731405332670974022796046270206166518266267826929029833847192767594995230137036886287511464156983984165332326598612824889395890619038120797566474252819659637068037971129783526858771075292704538505350948165230063083809825570596042174556470086855856916740125450470780403427787952399561049311536558370328770437478455295663103013802709788795305742547391133397662387187767748069945162154106248448149901078939322268926130162934291570886966715693122194997783407059750979877741257886979469566536903712315024260877891019576301138470948403361587619860325473100648045632677760726120801283105003267646299556204174386308917190911445060132707736378017339378483615866115989561864067343496712610643004947489688287039202637029987155567330554791956714243817498603738232436384511191452319562462964936156121801358100592639517859010626997038189526943872219900434581991688534464052783148255061898490623070216194189709149049748744585)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [334986226591489999765774822905111914536,2700651025271695108202441393321888502425642,649255884387178847676770356,4952056379684330959547406395458,2572472060214820864114265647016114377161358413055940405770180450170058756708413037448765524473572824216938040843214891075,2572472060214820864114265647016114377161358413055940405770180450170058756708413037447436296477787908344034233782934546500,2572472060214820864114265647016114377161358413055940405770180450170058756708413037448765849180309085388729512898334926917,2572472060214820864114265647016114377161358413055940405770179445564037933307963704843328611457465535543896382875442980934,2572472060214820864114265647016114377161358413055940405770180450170058755612108387154117250634845751818659625424063146055,7225685358872989937693608348687192869850433166860409209853813656234056,7239165332206565257590941856219805007110485011805110939551662491150409,7131325545537962698412273795871726484415936434114948649627248050153546,7077405652203661418822939765697687223068662145269867504665040829655115,6969565865535058859644271705349608700374113567579705214740626388658253,2572472060214820864114265647016114377161358413055940405770180450170055765380070656674474686720242802324788900089034811470,3972362535365825945616784067308039412575858322605634181898429016879375848965253199,29089811796104050601403483587566560397746101943458333454010474567169476594801576733544525845648687864432645749630801885112400,2572472060214820864114265647016114377161358413055940405770180450170058756343037628114710566926866700164963478868951410770,126832057669742074128573097935170988650404095597977423254755921155622035246695188688644179,314022468287942000013948443239271774555829884406242725313742608092099017845586883944159610634691549057662183335372884,58419818869046990425393346935781183360337623007103336808886671199845853269,32543587378991793505008524446985055609163824455950881038325229314134735195396559186006,94907467463102295178593687340249623241769888810048059704642658465257860950804879706715540092746436926243479056035712434365889646777344305239,3972362535365825945616784067308039412665050414364177463710570275345923056953567320,230706168931177806604997564019456715134506593560673575643058704807009299048537,1889944935884208591708140044438405194441795620819603817039366110250259100100307034,15482428914763436783273083244039427325488781146472488638807297555791256181681372112987,84217664459454958391423646071099220813569877588839978844128929545437684483616487353576292122974333020,126832057669742074128613551021819741809666693306628187911741664362745988363992777579669597,58861530635241586507789171310966912989292222311832551304197421861252999262,360820133009084643131682583866002527379002354572560729499611104580426546135626739027312890488258065497381000968239109395292727391,21073691117279812518824064180356008977705848119754263804069318247793121334956050532021247769803889734662288581513697168566368,2572472060214820864114265647016114377161358413055940405770179847568292159221684299876265941496576963808948807413207771233,265088767435331043705602011345499669827454304717445268048366718923784882298147361492412514,2572472060214820864114265647016114377161358413055940405770180450170055763187684374422874088286015506687573325800433363043,2572472060214820864114265647016114377161358413055940405770180450170085694010287670354045583370230860064592562546301577316,104211184899230008308542979273548481610275155581514049941742599337032010804104533544554757434930370862568225905266847011586961259429850359909,7171765467547778204883588943352656493419522165055990712776809693423718,2572472060214820864114265647016114377161358413055940405770180450170049777242353276377246855454724181218476106706996799591,314022468287942000013948443239271774555829884406242725313742730733653039176448897376830234004855841852083402216417384,3950130454232261236095458438180380272655231359107150326211998119334271674109503593,8511555308998877767772330543390082215229153454517632638711553838685183266075328900373361023101034,1889944935884208591708140044438402271438471951041852269443660357038001292862138475,66895049395519494988544379433152119493476990779658979730630764,2572472060214930958781011520874591188535960543408333981567513355255967910643969116410773833316938347863650951842213505133,329669314667792014031366332639757215859,2582563900555343346924604796779102284103776962644858328669193018385719203276428299643320375325609017192063816949328619636,1529960702877365596240735352364027015702646,314022468287942000013948443239271774555829884406242725313742730733653038819615190145789750764814728569955307055327369,172635677632756224154225108632981790447614755347693985152029872936846437351454900514055517784232495227015894219890776908473936116,99640703079719506311493871515460894693967830891120287934753199,898207368608208067687510809165814438370394677687193393438350452820787986333912177975600766195389593397708,21073691117279812518824064180356008977705848119754263804069318247793121334956050532021247769803800596934535788155579205265870,898207368608208067687510809165814438370394678892544052191923474425755018427688968137350612166468891158995,5538209353589035108580379933656509710822828653562204697517169234450549467293733458863547688674479885290998539754257099263]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 49935578812564472732342982774891727982302714236274150312657963165555530762157675586226417245163546507395928453090278492257310265900510425394440964530308544333638335012594352053253134407552506783472947088772564319928995058945402084356528480568987281871870228472671314703599973489792787378608836675562201378262686933514525057305220487885051454058500243157359745112375085118004591632760035952035370930257571194207183883590514282018784191224738302689606629987736847833138087573348085677991842970233205765442621958706899147810340893867735278876998980193780541507489160666389495834739735294535295137211208945737552719065053293808816496879467239958388844978941597049734847419255342021098176372421766873973645414871343241111900690855441064841024572986981836304750467347293257623496550336952838172625333414573912229563150073435726456019123692559635914609587765597325816515155002022445994432841780159723367595283834293821861642046179928224495026137472514652311071135603388944744543649160101840853910370753220309760399487602966742109014050208893484385562956555514964315276123811370788463809185379985373979976527796800368006238996163050818149326418075291513603664292822210277396343988300495035354641932857174499512982626714256834659380203979462074447655962904294063547530972630592941281630818671744651490000696926912468834299342020743606587073330358022765490593177858020016062861955700568866546683072758016072743732376222560562898199874032690316348741690634855457864958021879940611931216235955371827669050098752360814897291429921899866765703982477192031306386323505330620958326373918306899829098709159814982303525604479960682854544536993156352877534075885522291941624462043776580190937177850180488989330674099335888782884212055033004902430381748029712657492420826679616137161412935424952512311609512832501356908205584420193048863475660844965346934865337922272380826634630151913251421759607323767149078840877853094176516316184770457477985243579895198976613559517112438114400070686433273859992074041774025242194357921240279927626475949071011373351010190616740598704941289680111367848270406754238355431596403357714141401668097685957124029857376596077738954736398376821703931328349287564029351562096401392482304299612054054298114916179396219023613886460508324243982262170899127193491664153092573004448073334425425138812494021950157416564911540083979090543140004897083419563796380505226781676051602004359369813424100237738987380498411315107349803334421923955605539001093293423315211527998742990566952811142280362720294770546102349137888759799566147478503870199465538698995578100267973649472091117364548310033754598610039138568677834710811457586965878648484058090960656229628899807189360371939123448328140190065088678670466708716839930356577361409910894789311266684517964551919915416426852421710539215190429314156473919021906802399428812985704771657849411623866277657425798297908920107645880467035081393919501594329049629969180729978200931739146191517990209781723987744803479541155407157806846475972229390794498916062020789473)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29207858387112193772855639057639945,227315350190574016859854454728006773258,314022468287942000015116622269572676996850284460610773613693061300131817483804402728179400764655930491839470796646923,314022468287942000015116748565803695446677566453768134261940253456048466425272325189631166505672167253651902091602444,2528847396715815914316683266898704309571896410087717391762791785227515455379809559309169614727335316842853048860273888803375047354893,314022468287942000015116622269572676996850284460610773612688577896910618246642180957628269288928385611662643137980943,40891873363218994148024453462403600,70713415551531770107532136384520542501311950702269758057851409,281816538684227137607647391347250866736,2750661649497321122535631345894469026225867818438016393617512201124462994466858179416768736294434759022534357256510543036586423069285,2750661649497321122535631088995744911147608989768376776284871495403519745901771931793371628782868333314077622645634325773505947347558,571203542291081248577120023485833457817144836247986342317129383436518789877080613841953926563345998129897,314022468287942000013948443239271774555829884406242725313742730733649750440931199603449371710375272522329168686459627,314022468287942000015116622269572676996850284460583807084003197972291782611678431097552612213562382504862087743908588,788459875907678400922893273691903837452323081644781806997159237918760014685990437979843903165992678828781,362233777308136082735086428895001848559,344805887039287623527365178567081727212240178319258967270977467474936800899744970891783354259732679595795855156816629,314022468287942000013948443239271774555829884406242725313742559058228020843650794830666200769610502294042797934750471,2572472060214820864114265647016114377161358413055940405770180249302770297067535026851546232191814800720356704167819062024,189560941638927599645127600290375898349348604923610133021605049896892056159554413638809625754013202342995119220436897210961079050,16588313339014012692883987249439732567520032009806033205818376040362178851477396414745493666638605,434691713674812529230376738795534346205078333530008267482234511803372353690972982599072149153688893401385975528139536,4516296646315189452987548871443,314022468434757268685624873875099709789621970692146621108644733011766970357666346610231448361126604789627730350156566,1131140821460894692720439321066319479983251614458752402704351287495229038983348931467655525371527743777562,4287252296636154095567379351328385879815590097097567061382506343135443872891351879994378805268530395191925357709711485944,19262640418534793360432759850814104070942688219182232782161538012030889719121546393391265178028467308803088300080331650586184545162341371,571203542558136669054432295121437000007469660427619055953803566625823619494029501006098004730648090225661,571203542558136666567633861851306821514710790289050022384273431387026781446873590469315645628105927797758,1851276984359574474416052219159878210202623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1510488964960380805752612305822344008670345969669819287133465143095553745824582002620797093197331091777106059773680480943018057202435211847714614642305782789606695689647331055214163678184090058467110926863974478599677602041283019007759629476682178126972381416540072028495208610982631771424017700903867195198055917933614848356728998968128664622165493960049087029454939775505805588065763415619499509816807370040335157429448990612131243498463476545001312000660326508841815955442858539904564704796609524797741680267783213870855219255518725701030950721846503072899052674953048080857103415335164967599682549625705166626747179793137050668053762029484485623611837839144327934957065106708031869412368816428713311242503640062260693883811283110623608568365973234938321439738694201438775441729140080936387727473208724873199138495710200859808872358984963760434930122719319210051637748010491209722827237007363771767166500575968309543928848749247478960841306613074862659074386175233570733198798401178868889504794231716053991655828528308258446255131950678541753981896359970270537963399374153080738367453290185321983731695349017181219629712025991558974553092551653898246190658889987955692378848386423424280551803613334057410414851346000458508607357790180538875656898579512742891031986782819738572108615780980653273813562970204525536750099073142391978653306394477315491534340997235954879305341203175967774061600014041032589494466167028108089413633794041891105506037177716965909201044577971458000269272178487848931173987793467058859740652368083538972461803031333039318357882879853031055062971242839235214475827488935236293277136448358130311789671727283811592072890467152306758937734627470350832503781508474678538046272706758505046335500681326558528782122581363608020217410584732195876509967548455764148209733099284115111474519229210960731272208877873596161425441689849811796403303078392142411949960253643184765659709774332616677153776257577391943846195312341484880365513378101454012239093313205288184176934022045711444641683865582520332113363284943943513345368145558585355943060393434923598464930897096913564598056505683104182374733385835577044475839152544023736118243319273500139370705129163803312581204549116544019088974776733332924871384413668460723865812067951275331043642074371750524424252288310932558146286471503114272409000012966429632853516704086274015294759626694932861597341419559888626071199236826925994718079681350514589479593647602826572552188132755906278048500518739837989773676555659838872533098082455640521203590707928041973594211479479630991923761948844225812132901844562827295347615225183741729483350876766809384363038082794755791386730450805542995489840541892313628206667443685101256826987090431473006682866641999334208780117737909703437831328599699855987023672045604944676618221288375936395204637447969064658337318713696253060686499092669217967296875369)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [522114914923080701768647767422137602258941192713810143781284746000221162585011209147944932355509293358894450391231607,38332820853852205650100680674248827970290010249488904585891400039379200597409246856067477262508429949003762871580,21073691117279812518911424889049431753349488658405202139921394448196463593559116598002821862726055604126670768491976928111904,38332820853852205650100671225107336184343809297226189796295438130712335447802615487251916292477986710869627743666,38332820853852205650100670727541206872051175940880257831153328728288647604427111485564849595834012118550560484792,38332820853852205650100670727541206872051175940880257831153328728288647604427110836339559676235493863339151437274,21073691127132418417235046384954113281002272909366110315116983917946259771423009395960122910751855743739571637194072847920614,9835095509746352318654954708035081752895980779036318940585148469359565055660722962260793776048052957249383922,140364493483218480764024360241466246535154642365574474490327594415894027356865996809693915565753944546264472839239582745696919217599582274392272185347890680702867954854265503072750549445225983]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 349146125592909345601813700484799507735205563171606418357833878786115431084954236692708090064928477202510631537314696590274091203799614223437198890699385724518317459388259899188162348610476213573748707959663918867930141012695764094240725677124607041108326405803716214561347571627050051659129389016518381009335349005113429795663287976193790335341368390699390887462660969744264809306399133208912161978285545076299475232317327869019321647593058850308735023238984032075766325656390920575320040098436294339660380349499692031965700853953766864641066082204078486654182760465019322163817033505232346728251541581506123940398336960160317396818414285922900647302150229332796901732331238564835832181605583749586976451317893309786239107785848697262980633552891836987533466906769121670478109051664884353295596256912478885967057922291982717574429562147788858512641755576083299607223002077807899034720557363189382548503464358504151552521665203173408807072487549926872308036657942297666839787597977714692501912337289117506166250410229043442885355991248926346769347038820328153306518402693763780457704635502739619803419184498899413815658459717615719667842569286203696140543795287526113781314176207179055375018219945789469091274504790643637392995699236096594145471758996240509950721691232004661952637997079873629436041608119673657252917475595555536973213965065739218016248542153692391390669892840051952710441831288700023460911427780821999409365540554917172484016160188364038389391966965474274157497858839645949439479071081995350885455588515258467448790841761975906531108383294450416873917001768323703657109096728175163269787966137898619551135083956766555267028506644112479993251474598919170788304322623982028668997672631459104024555325104015213727440104080905170709955525066113799745576288362709252977811125483757108181089127098694747896889519511043359384580439294376772815630675397289262699641638141021651550495094746314799426213629336296854520631054614598365837810224578310752596574205840511852063404986360886067759543315847474296234541524009725647850529007968806898210053609939124799088351434733295772763719659967154703905340255140719595048639176576600436776592422240699117084122783881685829658130191613842881638495096777168526989153183281943879589760402580018803202430290765186362913005922403882923448956438021589600014949675953954391394786831277499025584414663663199408088900548564443007324929219719925628462450598715471788190346115615922603935185545680531428576713588360477768537047526999224723133051515705409515288035893273984305688376667653258051610851312772902554547675430257469567183621094890343682672288304542767595470023021601525092737695042446485437890544270287394125451762852832310970212354862676605086032052419469443757473489488463776125660775552835840210066595184889703759704589930718735402)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571203542558136666567633609884101254821586250377897289859553109530935399167658565909784551370319921786550,314022468287942000015116622269572676996850284460583798855275158784227631778757686742683563053514724096303100481089207,15577653234929713199536579652267708,8791697615716528615798641383183765226149403743819082523916508753678815789080353239289370574840847978202630866005046322824247671713887936929975086783,951961242420475368740889423906694769230747165073837673722414868640928272489229892743140354171299208212160,4697656369089957581846309654106580501053124409539249802744751183413463093502645643153300274387870008614170305,38483200975584932443735373813912667392497969152829990842775586494705335191273280388216162182383843599474623622850,4697656369089957573698165748768629823599461490172299932000634946129757365255797443517429167497897751131303619,573444380992426461632773309367110000035601478678187028820391770862326536348009535642723499218859276218052,4697656369089957573695678950290900958908022311456170584613651541624543516336675512917180022454006938115092165,4697656369089957573697668425532194706996073678811808122611739464313387485772340396448247637123981936435506886,4697656369089957573695678950342777624579446066266079961590008860277098305767263860459574876144703694159589063,529502941465026399347142930940043194782587983841706177189397023828775769085021428448512810029748628565690222385409736,573444380992426459643480363727963431414072486090903668418567167672935666586153628070085511168725774085833,38483200975587119861321921791300125754624835706324639588033421149867160387209480508634052821835653556518162378442,4679299420636255609190197172266254525780787060472674054664540104517933328949969644566030274491177338688089803,38332820835931787055612866102042207567457981172126452534132561584489426321775660188872791503448812198664920477388,4697656369089957573698165748768606303331335160320104519144305056398474669790162235277858652676146143776845517,4697656369090224592450999565292248783850121861769287805621216201290147338122822498388323702182092883479342798,571203542558136666567633817388954247491391007787367471513252750021188970222271852035459441741138111868623,4679299420636255609192186647507532895231986596771106899641181560844015535965796122709686398700776286045974224,38483200975584932510501264974251731481176566718480219689597230673317343477170289549282673986429331936259577327313,4697656369089957569621606997673806356668251855980100386135392453319505908166738162067718834880405343614119634,571203542291117916717756756709159379441729532313116804637737847112842611039583137969642721410960582618835,4679299418448704474562118354893454635379841023051839103485021644769380513252912516093120417266114910371294932,4679299418448837994123716116058374664492750801938676215074556349709104506584880365123007008883197333125312213,4679299418448704474562118294140587591058678137776003257006719655578511118761946500382830900666317355926793942,571203542558136666567633861876636782747139902634038571179299096959558547463456682757686522531387248062167,4697656369089957553325319186997914952201883082912148775382859787683445963105477992063044022456184958359809752,4697656369089957553325319186997940282163115512024493763931654813349018494871494575155332393333088239680073433,4679299418448604350169809562188862827833383075196611150445753553692371809146101467564911247020917891279204058,38483200975587119861330069935205471108758994980148251432474019259087552461387371916227251965761821034721371598556,4697656369090224592446523656164537183802597091683771005203982206201688513200223114356714751887228475745087197,546332624233171130998039108121813316994567029493181209787223879390,172635677642860377021044282046682246010597733741199939938168412579349634460966845517991495471556162888994508423117369212359782113,7692765909952062592126359440218774526795860352418296587208525562489328589823245306795850332705500641458813239711917341518625857285314500372876865258,38332820853852205650100684155997179704627782357840535524515322693337268325709085538006621486438694584252052385662,38332820835930419923687706683932744476914911438459560502420642518314216947866539039450694228466410734800613781425,104211184899230008308542979273548481610275155581514049941742599337031789921261487771312405680376328191940378607576008946191773883411921481650,40891863459698679828973265371279283,1039008216430527071261602209970747324904789551568344190169313360999193716742435195320992378805,38332820853852205650100684156725680539212430759435333739574142283328170770570920983100879028790114031673379237831,38332820853852205650100684155511423547818730270065890533668951303935019878803318684333651416941731155543240847304,2572472061417531545072638399380658380613453682944362528723692532408519687650393273766964797547971078185601483560619978707,314022468434757268685624833133882920571893340735110936906119279377264473463477494583859492148609306805494464412495833,1163520389965710584831655014774030386188924520489620463005203614995109531882514533066383973443597223793293041636386499803314130542013814012540062404183712396223521971221898961202181420002874339327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 34762281835800693362311935158416560575549181320571819632254943915661614036631452238777241141047738632867659182887624460715447723601682097412339486973681185447714186637724783791212786306552958841256359756453357937240148582974748155821784821616033283026518413325979754553912257015716645713563267484207081592582265952855656073097290762106117999268704441238348236535925507390904066412125346113182520485121251438275037575275737334506085613584670400203356191474385212175698287471573864508317702194283158147909181829470694996587857601941539370419744932793073534902781670863652622899551035897093001366945253920669579671183213478605255551700888785246147921253606629770661799084117136143098625808525093936275353852966865379643386996594876583925859716717326390225933063816778977491502339932864386377277360157638227438612112068125849746028865053324214486404919824567567836438227024444571782785255489682716685020676792855985693401276534544586599051989253178940454129693539957078294909661221734965028929233351842219125019189843520424056840813263089069025953164676100722433909060938698043500453578903057160652027344514051836278726693118059862955255458352883835854020507334074608415375649616882720785282815759990339078605020950402372191074849102218415877429852055325384140175434083464228808668682699068323746428281122120985604535725832825389239065222943400486104285073950443952929307798902486891614528412165705824044437366508153805184975206955309787841049709221346464082727698061912026452216488119012633357237425406332543795876625465900581516327186267573276956614577159486744936574022898294481269146833382059989908947407459953651274335256554441236275776184882561349076965867982063385298680423479735269469772879180708632676528571157955351981239363577106328792223293048453033531158247865518819145400013911230722028057398169286535485230734635448666822737912951455319843620950635893681472081668420746044466570733373533130697591949413139075963821651929815238258092540803039976483543735300410686692078007990021213541164577029413313279504274051352328739263104172098568257294958385118025267562963572024153100595619701826021202046826166396179906661113260694988407217224729723691219023967078392046582455736375633168237747471469906168378826538370998003615884991663166800406741566919366165893291410775081945153815488470136231311609547100328627119185785228577816235493623449706228608219061469918274516052400452891105225827013434384067667067042743447151634579185068705708644626736650908144685703043741283471177505708401497844503698776163701313932910928879916853065809362378228072617495653385574351453163830789505566814058363932346225191293600505291796178787890515258501432738965782367713614561999704987275772736570930118452700525393433659420666506591108904043255657198340238358787537714479526807850126261215967896980573958370624277947019466017449254998552386627239967808984788420295578847767522908230831984671387366758284561409074285489460136510492236823964832894820)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [571203542291081248576755773068541133616347437140456932522133932154195848697199814484158021627394855645208,299838397850316280655818777,131008865825845721011945163831337797624494037312801080228263035966886229890327395740312081918990738583165857958038104758964146283580257054790,285804709538534381779718286987096436890,41378641290188386458951187497988252,571203542291081248575541605010900052947022773448692233205482427879788260847261482167446356376439243256008,4697656369090224592450004918819429210565811097272994163941015288988552642687941570434537383188067816728277193,308697191981911122353110750353845740914538135997035814424168919095155494271439952443152100468588409482893300257829437166690873546,200728194681059286360636526046059016397,2572472060214820864114265647016114377161358413055940405770180450170085694010287670354045583459368587817512025854025248974,19960089889033437212155476648669392,2572459745434510512572475451478531563648080929628055540449047089979754032934012102478686978563481877882028298321459785937,26937050498851522629843542625104082,53062953329444888822067493388482989348450995438493291197702100356413003376077681109599654751113510867739556819163,131377509058502611449714507150287023521829350442924138611398598231178215916966899086200161884690816549210554771865400123963936822687801913567,6394118513020927893453664762760195810263744647510316002822272819557650215429111936538628077723509006735149944643423363903299146754986255079125922041,4679299420362849231924178041564703723333664793675508451338368881488010331203779455801371523422909574963900855,112398296289695724323690605743798191529987735576428380123468639652898049449913355017553855576783670387609210186031604336204478690138089697741,777481973457734002106262608649976804362994711467426478956769448899803275588417975241735141732294273839687589426244429648868776447621891329470936,28684021986005595741494701021090077554516321689743176198877733997502638649518854717277738079745910750217087939869716637267722364905689323792641542204123915938279935]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 866903291227230416425024262394828888158192808678724667335251251472332923691811124363971461534431553664314878683610465997897075248094033509932523057260475939874487358612641024249524147727406706602243989659921957506615779658085996530367945982295059377321022351978035119993028250342565647839104548114679979957109179369780727948725404027913968991973771863685759471153787564619806938028924734394739092304824012189472079483401282700519700477809998201921927142489806082395824341398744881381736819941689614773743049727239658866397889480491664179232833890038977630760090931593485519389798586628945812819066061663741290666320328621621606274270162516361805400093665588653082925958730938251002213875007739776739363404622605179112650820126985754723470401768214740518153079673259680404385183920879328358804193264890962454586956499862011588119862133299728045741901817699615115084157010469246973138128735093167797340154560762711486853885350958778554524349604687138633452858735617673135553909962214012025439411762178622477499562177991480277177553084812005195200533047926635996545134177210124015791697079060775162574984929947159293982676321804643130766330236856988046811402457782882912219876557010727582278337384435461801218990051117460193271787646118951435247452880464336018170094814390169218428363166569511445773032545502419371597134812167545307646679590673923384442715034713989311702618055697906630748466963425625201499029778907815335398185714066143754545490020480505476117834883264772430726180160951880137737011542541600092079663518100955780788556344020217144445627698237111636497218159500519818527466659779331937620569993733508246798918974563261061719427847527673374982107641191344598486438529600891320281698063734950101660871905963943777913397603770255453402955831223115618770135674762923909144089190312366522932668686144096516804590443271776600975732563433242151442456171295824737534163183696233180419453996848180126465334119185402240974779908774356489827976199966355981439424463653960641979282966528506378193831301356156372532573999666742072817558407303102047797964732500702742529464748091447903398347389754049562945948405414994041613267624947231229226416398002195346481139297443489113895376260243196462201989614479437989788338615233105674877181267892255158324108473615197919427493660631790808238320163563452045874674331989180525125145438923016460298645523200227741142487958835294172688299870227541871102583398241207697330465524904140349550504202522741933493646055418794287328371838698422315607426924930740042922784413737335037918865901382859441472180568627705053377745660426337198411528398301218919149591992609424736009687594590737765748368169778815035592579299204665450091850867379848215333839149894704247675370421934233002284649025505208141777811688241279231833691046459979359357879453729929656026755881711533703543980035896)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2572472061417531545072637798585415664425465343274064972015335224532637533393819234364850024609354180249500165348884853274,148890899073123130838171497722517926820,1310985411540351201164347990257551840532167112044693448694121418154346967535893333410993486727398558703852047860928199667130469862816707915133861,69726994908579253976454657868282843614833296098929943454823334307445990736968355772151147386189755388,571203542291081248576270105845484701348617571663751052795473330444432813167661581134269366114850971956222,571203542558136667562462585863129051231993867131263789400263137270462971006227429316755117691069681218559]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 587069977537469024499812912875668895574197233796753394542127285610654422173262247628151562595970915428572834519987643943709359060234701294123046614402134942456070336877596912475430093947676466996374089984815705599820985796958773542864539346025974635431824035548464947327981414269316937824674470673072484393020287538698398559821395848309983696137350826936869349013122464120883874814656216745071609953617440032212134201644269875044232306557274461056491186798310910447116133653556775139872929679306749037771843941852650028009235154047076887918866304522352118748261194560625434957020959674289894229163932332542580367233674634764801821100988097795043496235325670569663132976715870092038769497150130770948856590504314832541659854412619527139871086088997416319096478693845970532994227258022532876172654996632759430517073562475218259489133697302390862582780074698466567642782274026013621641309424911036820128205792968207813011042983210580639950271263353552765290451876757326068961738121371132065906156690467527967972702102229314243959312900188748812014590331836440087776614391726214640003802821223444038273054054352454556201450883564635305279439459365552998788028612189878559374319282189842693291168417350128672603452056755307997615015472221458414418083231448312960801213988931208335693405462677290972024450420745715203599493532581216365989427663563138531582156116049111185387350306303841384897411899907312356662839590295966322808200868270204711626586808876100075565632360467713193132236034103538115822981255596138998593845628333815028226537862004544376886990579664501563207017038343003357488599652062547627510556129927241293601581309913986402891217471090106597111106509524712779683330463616105592792218079071734521122661304012768391780423001345099386898368037853940881254276714386918858778837203040139735552144771037347207155695083285950272591168871304454644729803443585261701636510108949960458976157801045607425552839597980088307395995170344975971304084922117314754262026084716582638930728737754664878609666547710087167784168343625158438545714938688295915465041587970808823098053460090900154266582124744869025431575636568184975220333789080093270847669481811627165090397261118473163269758759446697580937120592179377944757880558223834849635168699627128450648876510184729837060995357094599115445676050750093345157150888743213523094051875058908656892515699558647724671080424574142813073087942630308409913840388694099667202925380513851827663355151469493527371184281200540630264005293055644053302944852835671651289438516370832841257985032414644781576709438145984931587991092533058240847766737411307771652919823699390854968147563642922385927806231599149619698720299350201811520961446921526402987577456880737622030932074856055857278480453343241874486729417061100463876964139813)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [556487048230952106929076736560045461378174407935477792841473674188710718819734160989607294608619201425324038830315733235001246955207281843507401013848028172,131006503339358100530484935390707332285484727379964031635470818783027168945675391544243254881609666483408314694585346837730081851067750003730,571203542291081248575663021822997203502221702494134746263231881424134629059063926136992043902682741716387,571203542524761869131369389845774414965520465810483383377350035720409202290236065787903780401149317854675,314022468434757268685624735342726811334491156540865871946874539858260705400032372624865091756169132492251590046103017,172635677632756224154720546892467057272692560729575862676039295239298038174240138157067433762314304516862181858674318951302936063]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 23089098147028365839045796888280687567661342658545436142799871012957391188513776299866552973018501701791454764107127384963903341437550697014923968516351232051341736375829446693041342659821054367915676823330064483925951678533226670187254632506636846091435093200797623899372049093832246670499972433319307128232868443057850780333963863975148057441722154454687573676740066175838958280054801527464033210055918088605258100131745852762075948595418662322806311071739802139786888585350374097903399487268531918718589373369256573408674725644102093029156519754771486721361221081319612546814900512263736517102797146360520240586987569639012712858443187759155971087921519574857598788772236339936984299785289175755394108184544933255560764302591621654505720131681914022862594369765063385913857974961752603002839955781091098098470272740959928303274532038114764995937776042363781216730742812626262860975357300800761180655962808699674612616463441848647423730503313110262055416385435069952185059270753749861677635338000157167280921474066599372879842960883452892565932262810948631229331840997427802503728619164040762008751983554630623495633015429667501379788735974220805210493201656705081146483577454949019259304800059670403816886441477469179124210332821822893433767457294976935527903431187229597267168458804412120524719489520416326962829962259519402797080788260913885237867141854332787082119059609691019281880237257550497380518493161204879316261587346230729666275739322697817573160466190369547229618232013976428121873553579734032410714108000439115234264343360747179962072593588385245714100399283601901412554356629364607104192562039222740049738034386490278143638559777894068411923545710844866054470072278517886835098756129010671166250436220348145293150292156665280963176362683962710107267703305885459663289894947938997428886463255592527828728867913460462129203002844408475913656247607286795290316785924069691349493321999313844547177850881463494032899286532227385915285024995216630927214628779064917045413867801150573762057659244163954829760541919719177850829831610917795024199824444655995562570960414746939497033630177787066787078484790888225997401667383970920548609349520827897473728179302916728846172159599404574454922929355976354135334933859836043634999624589822938358284180347855178444307223626660004092900943092275291981799738181811868413157995426354010654338642511757858906159701120830404800607002909344544384512680792117585996403481353227366304798832215973966911915152265280931701470667148935849875688979080143826503004782753593449774852703424857699349239976721684888917844205086489259683148000319109651790722493492155773856257867782236068872119392691948485301550494190619250506318076265947399107265703582225231453513963348600499050918402639962011961000507893882288699277023058956887952245538)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8511596058176178463922687728061870558451330090201409113137614051201903157669433202939815048361646]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 175 s19 13824 (Replay.Compact.unpack 175 13824 728736700945111383081608047630872286614574793780565830401793453361307918296578937070382522152036353851896579268084695256864447977504802341293515302373733411848672015505186981844876002756174225637763429719777255542427684124953108558005610797155734217507555899245482419465829502577379305826037591012824983447349762309413773876037396464372306196997592983978602449968775490831505311919012509749716071149727019492708449976638445531580058640559225143885242452560180702993391632957318151848605675304392481153418062685780771261622828294499725809320982538503116661084606939472988547961177004359748747071219315792778780535526599842111201728461297472491595411967886783968622546734326929334686952481272925332605207456815118913595885266348265513844458376124445680214486690203118049144211082274542621410989593638793045150196445073375184261294766217911811377670399349411294298512407802310736727993510401642093109363459785639450075866690127636700649669119182196)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081344093305591787022508465914477881096238232874574874997640144454221832 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13998
  rw [show get s20 13998 = 61518081344093305591787022508465914477881096238232874574874997640144454221832 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081344093305591787022508465914477881096238232874574874997640144454221832)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081344093305591787022508465914477881096238232874574874997640144454221832 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081344093305591787022508465914477881096238232874574874997640144454221832 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=45 ∨ z.val=64 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b16,b22,b32,b38,b49,b56,b60,b61,b62,b65,b72,b76,b77,b80,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b8 b9 b13 b16 b22 b32 b38 b49 b56 b60 b61 b62 b65 b72 b76 b77 b80 b86 b112 b113 b120 b125 b127
