import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4342021)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 40133852209159) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25840603750407) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4292879)) (.fork (leaf 4309263) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 4243733) (leaf 4342037)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238247673863)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 31338296188937) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 35737953378329) (leaf 4276505)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 51129237069845))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70925010083873) (leaf 54428443107331)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4358439) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4276531)) (.fork (leaf 762625470141591779518863147028) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 35738356228151) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 772530199529286403885239795752) (leaf 70926620696633)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374841) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 69823216607263) (leaf 70927023349823)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 44535388905541)) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 4309319) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 52232641372183) (leaf 65426780905495)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398212635)))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 53332555767885)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 70926889394269) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 70927023611999)) (.fork (leaf 53332690018337) (leaf 53332689952801))) (.fork (.fork (leaf 70925010329633) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4211047)) (.fork (leaf 62129454243913) (leaf 66527500755017))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 891386950410734484999266664488) (leaf 4358505)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555315) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 70927023808631) (leaf 66528306077785)))) (.fork (.fork (leaf 66528306077753) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4358525) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243532351) (leaf 69826975227999)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))) (.fork (.fork (leaf 4538757) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 965653078595662189055595044870) (leaf 4538759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 92918464454789)) (.fork (leaf 110512261177481) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 88520417976457) (leaf 114909770817673))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (leaf 101717107876007))) (.fork (.fork (leaf 105015642808487) (leaf 92919941079177)) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 105015105872015) (.fork (leaf 105015105871919) (leaf 131404458745903))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4571567)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 105015642742839)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744801)) (.fork (leaf 106115557171361) (leaf 141300197728417))) (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 121510330736837) (leaf 4587973)))) (.fork (.fork (leaf 118211393151111) (leaf 122609976598727)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4587979) (leaf 1143928535577245169356555534414)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4587983))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 120410953392339)) (.fork (leaf 133605361361107) (leaf 119311441764563))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))) (.fork (.fork (.fork (leaf 4407767) (leaf 136903762043093)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235)))) (.fork (.fork (leaf 122610245099727) (leaf 4563499)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 128108608643239) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4588009)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 129207851638955))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4456943) (leaf 4588015)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 138005018599603)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 141303956300021) (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824)))) (.fork (.fork (leaf 4555265) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 4 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 16 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 138000991215671)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1335307)) (.fork (leaf 1138723) (leaf 11677319179))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1597451))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 1204259)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 16 1 (by decide))⟩,⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 13825064995) (leaf 13825761358)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 32 1 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16644333688))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 105565196386356) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 116562057658446) (.fork (leaf 131955220676686) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 136355548954736) (leaf 138554572243056)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2302091))) (.fork (.fork (leaf 2482187) (leaf 2482315)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859)))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481611) (leaf 3481739)))))) :=
  ⟨⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3580043) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867))))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2629779))) (.fork (.fork (leaf 2695315) (leaf 2728083)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2302115) (leaf 2482339)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 2891811) (leaf 2891939))) (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 31072878644))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 34159886388) (leaf 17516986432))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348824640) (leaf 23691001920)) (.fork (leaf 23959437376) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29328146496))))) (.fork (.fork (.fork (leaf 30133452864) (leaf 31072976960)) (.fork (leaf 32549371968) (.fork (leaf 33354678336) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (leaf 2302147)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 49 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 49 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2891843) (leaf 2891971))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3793091) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169795)) (.fork (leaf 4169923) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014)))) (.fork (.fork (leaf 29328261198) (leaf 29462478926)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 34160099406)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 24764907604))) (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 28925657172) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 28925673558) (leaf 33354858582)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 22 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 34160377968) (leaf 18322751608)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22349283448))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28791734392))))) (.fork (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 30133911672) (.fork (leaf 31073435768) (leaf 33355137144)))) (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18859655292) (.fork (leaf 19128090748) (leaf 20336050300)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 13 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 22886187132))) (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 26912718972) (leaf 28523331708))))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 31073468540) (leaf 31476121724)) (.fork (leaf 31610339452) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4342021)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 40133852209159) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25840603750407) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4292879)) (.fork (leaf 4309263) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 4243733) (leaf 4342037)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238247673863)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 31338296188937) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 35737953378329) (leaf 4276505)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 51129237069845))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 70925010083873) (leaf 54428443107331)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4358439) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95115071037477) (leaf 95111849811981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4276531)) (.fork (leaf 762625470141591779518863147028) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 35738356228151) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 772530199529286403885239795752) (leaf 70926620696633))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374841) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (.fork (leaf 69823216607263) (leaf 70927023349823)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 44535388905541)) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 4309319) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 52232641372183) (leaf 65426780905495)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398212635)))) (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 70926889394269) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 70927023611999)) (.fork (leaf 53332690018337) (leaf 53332689952801))) (.fork (.fork (leaf 70925010329633) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4211047)) (.fork (leaf 62129454243913) (leaf 66527500755017))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 891386950410734484999266664488) (leaf 4358505)))))) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555315) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 70927023808631) (leaf 66528306077785)))) (.fork (.fork (leaf 66528306077753) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))))) (.fork (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4358525) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243532351) (leaf 69826975227999)) (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))) (.fork (.fork (leaf 4538757) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 965653078595662189055595044870) (leaf 4538759))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 92918464454789)) (.fork (leaf 110512261177481) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 88520417976457) (leaf 114909770817673))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 4522389))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (leaf 101717107876007))) (.fork (.fork (leaf 105015642808487) (leaf 92919941079177)) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 105015105872015) (.fork (leaf 105015105871919) (leaf 131404458745903))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4571567)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 105015642742839)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744801)) (.fork (leaf 106115557171361) (leaf 141300197728417))) (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)))))) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 121510330736837) (leaf 4587973)))) (.fork (.fork (leaf 118211393151111) (leaf 122609976598727)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4587979) (leaf 1143928535577245169356555534414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4587983))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 120410953392339)) (.fork (leaf 133605361361107) (leaf 119311441764563))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))) (.fork (.fork (.fork (leaf 4407767) (leaf 136903762043093)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407790235)))) (.fork (.fork (leaf 122610245099727) (leaf 4563499)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 128108608643239) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4588009)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 129207851638955))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4456943) (leaf 4588015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 141303956300021) (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824)))) (.fork (.fork (leaf 4555265) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 138000991215671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1335307)) (.fork (leaf 1138723) (leaf 11677319179))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1597451))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 13825064995) (leaf 13825761358)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16644333688))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 105565196386356) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 116562057658446) (.fork (leaf 131955220676686) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 136355548954736) (leaf 138554572243056)))))) (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2302091))) (.fork (.fork (leaf 2482187) (leaf 2482315)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859)))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481611) (leaf 3481739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3580043) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169867))))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2629779))) (.fork (.fork (leaf 2695315) (leaf 2728083)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))))) (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2302115) (leaf 2482339)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 2891811) (leaf 2891939))) (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481635))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))))) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22348726324) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 31072878644))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 34159886388) (leaf 17516986432))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184)))))) (.fork (.fork (.fork (.fork (leaf 22348824640) (leaf 23691001920)) (.fork (leaf 23959437376) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 29328146496))))) (.fork (.fork (.fork (leaf 30133452864) (leaf 31072976960)) (.fork (leaf 32549371968) (.fork (leaf 33354678336) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (leaf 2302147)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2891843) (leaf 2891971))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3580099))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3793091) (.fork (leaf 4071491) (leaf 4071619)))))) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169795)) (.fork (leaf 4169923) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014)))) (.fork (.fork (leaf 29328261198) (leaf 29462478926)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 34160099406)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 24764907604))) (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 28925657172) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 28925673558) (leaf 33354858582)))))) (.fork (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 34160377968) (leaf 18322751608))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22349283448))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28791734392))))) (.fork (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 30133911672) (.fork (leaf 31073435768) (leaf 33355137144)))) (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18859655292) (.fork (leaf 19128090748) (leaf 20336050300)))))) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 22886187132))) (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 26912718972) (leaf 28523331708))))) (.fork (.fork (.fork (leaf 28791767164) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 31073468540) (leaf 31476121724)) (.fork (leaf 31610339452) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172598689319272514359296,37193103907136902041602,43893531317140859200334999466348548,29856974738307892275596510602104838,550807456103278101172056522559492189647176665143087120,1862084285640941804983915515925,29856945013238511299420266272559126,2416720113589386319141960028213,2416681423240792168138723168313,244597423605448176702958263867608043579,3141151405865562744826256945601017144402325800273799659141101005869140,29858083935002714665165517558812760,122303823980213910698657047717462380650,3464769509201671747809725468045415485338818533834045292291730668163209,26611551472501694385986224773140643,20771693305280312827445610525757605,1911588589766211018007340781747,2535586541190792238241093783732,170826244593452073187050580340874055866,186104251986539797038821883895200616635,1050918905173635235550242280267536661909696,4476666847251496850742612988105,37970849813664040400864413412364520,745384844551846867493296170711402332502250968880517373,252573765106094788093570493781053444370,244597424061034291742784208821217038616,1660170004276363735329113260916495886618058749764328213845787153586920975944683817,26611551468874179003327384360587562,22717804197570936019325552790081840,2795589178279578608743152335584827031729545696354209435959,43567507215594198805125342282715449,128285999166703519964845377171729322300,252573765135816230549585931142220648765,30830520495764038548345119040770370,252573765106100831984798803976665862469,16227898661188962097046248350814641,310731275328067082968666568,3763488851832612090560235606506,8578235629231797946403306023384807351382514480347958077912669798864736884023361413409382246978035,125836379035520505466160096229870132050993875224434054896207170039225677957155180807754229,93912587145765520826816924173921036822300736262646,300358260471527132423361792558570896618053245799836865506970078751822237209087]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 71312892148696447545228034542755133554341789493766662929483713826674193061649101979319733485879169631694382908767927999066460914186400351250897234900620009673742429231500894796459172498914000651880349112177944478616931880959144947930292945270117100690660847936993452892095165110554552286610524346533891526450801162596015820605581275379044039605832506874815276418396806411109245394632102494029244980234387732569838208251225173389952406677389714582251673670639520922175859158156058222623251617604160004515942376387996704667549604265699520686577017778331377590207073957885028420040818517080060616511033329021296207790448920492432123323052624404581603645728479710145053938827228111256100693365450299172109292805491563390723601787617762094232522471358805837640169527328235966423652609223295714703261532273330595856954906508586456664857260409464954809534763366419588405468146398925410621337355545663942860927720029581123705096530918290860254306486643225700621123599940662987259083112590399396689740112672689160293827481628147611305809561050157892274363717130099313658515641281836100987661363534475081023562943652665469595046065558006379666604084874924691941848223162324829616984376525494840911411384660490777285386092512556510421678739012737815126294624591550965812426534997541348174353472899747949659188968882707309648402080432618792687264836552748521881223665712748285533883645022883569485244948699428993696018636757100480038684868941959001206647757879811001964382007557342673448160397576629174306273335611295441583310313963837386358631548204391560308878547579985284035857879459008871610429979279472966439423110009975937823369109880646420837005657857422201070897368916858722876296225583542371389256504698084914522552619813768064875375792936389742159502591218547153935711132145744270513998078020700895137041806596694976156814605965881831497457795701252399366616491185429570446804194464825217184105690316174684208920044239957165837943722227271759903789963657563125994749059537351111720917423007614800548409335547737675376099491742867007031844759972121260298982167872526817531944931190168142574380889983923585065574438278386095249077031137627395373608859755423225588872064222507793595417449895620794640747999946275926930526962616317562696386492076897751575850358842303817094301263555866794903831608305683509227291776770430753800847590231442120532735339239430058992143713660730039612599541845566067313515455739727049332487444402097315077306056969632495002695312116572415092693535090089968214353401293470249539518313320064737105087040493126024488987552307528350238832327851301173442610542798158949954981050528851166550477234747845782966498735007681236332888233163642823361925614346744983865696626634304695163267520255040566190435972796913172479765691172184385987804447957967242139642577550201116680607034169945020647911164001885710424566987039926864967819657114371859355017827147704484027406558129014800202922174492074879380622926)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2341300876828104719811335405163223560131084,19180040270022906191279623248289334568771031566,32886730854116157514563312765433374896712696566341,36348583891762914624401709066097317,329669314529127012267222960764056244961,8377986844614212626178772738431411840638510931377021880741031659240848525057491772124907816162120,40161567950068951842328705229722454,334986226631124635566015799560618382168,20528264761449158454122476777116512,202659238207023025104760465515851087865225909787081130635131561627374194561982,244597423605431251298329449129104020418,233962301564954213651349218352329397223,15057344084753676663361158891143188020172884800936299651222835515618468450767804863470,562244015942239856779900088168110915652632579393627766970186169312755016068685337996466018707442963649527,1053681672813800285748591795971843364840024370293249023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38416626086343567190613413647854268716728497033631720683832170367837947387020928883131170286561964685689733275781620835942650713640481542354573281916584112585852494973918517176181211158203073480072221166996249830315366466418576729871471149992892119567627879555523262784668502483971965967696887980327032433434112816637053980592197281649647743389288172170682303091122170284851053952536501832289479878901735917415839152226438799132635700192912936968413378310564841573900659449612565112145016195672274894362305268901493034543045873639136614545819410246162217089633911831775542976461298517558395108261752395695435239471817981778909560079186001557584483169626158353659258598654760457898626411565961938392702832332046583883524247620436136079405699917274814259588472148929623251160794046208558288792869478336064770004011497781198807795963817932369187617838144710943887284122313540196729341713839079264043103819499519835152959673744734989126986140207556872498274988115222057625118393981549938328805248679788530285917669697315640183224588854171998490893384664707446324920631766854477631038547147438923868782981613741300907988543526301340850579893633693579485575810401467750621047625637492082203987897882026760666730811420680586786627665578026897971061031506402685514377103761324978446381113859102386871543514244846998749408068016532202494919162125090881695447741998377551672763210952832073871419283782760111090018903314187106586232773668560198536869827535928328925287970603792133397167480702572228792915332388271747857859552012896911448128562628621063380831817916320876174539310359946083555281884049455369197344598149404093508127146270831513636296620180611705964051709892590819418105141516384446233480213174933191037326564022991868356846687434408180009087187339805222718970685295587624330548693005150335848329763836104126341412166859652335647611597956281268801923600180662268457069737623852650457905302614781374537073107789816001625937079825871828806515422603723259702685785949030301848225147774795562955573962589366988462483589395995502911529935800815470093887663654908418347947514227988035795491445880216812293046749275534444422536655256313469267665140226893584477797179779745279516912807198626546588997636676969180062471040917541878437716936348257992918254867313397434367575282627214678961083819788654546208257424527053122233451916087360014279307311924181401706032677193651117650105450945682162695049377450632969388024612250547757635391637707722908552185247121555894925143129095194962776037142738091425982000013807776285913276901110146232653222007554337064799067724119321998637637029924227954224771279094789017268114528509166631420126486251684477203511979069245468216862358896044986386796643242209707832031624335412526904164853563593808526444756051447661674304669386078326021725375477264273159157377054401897943197653354236032478995607440702587977)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2308629783299049774904388932634775343338555,43567269502090665129625028923593790,233962301535226727747133575536386151488,3169205089899514502266808702017,34400878286054996355003299541554244,139864740933,334986226631124635566015735788138665030,140940973127,145237709896,3644650234838908657026756777035,36602664120129122505808,2439314167801031911181859215795346656302163,281815159004971260743622292214492959829,337644439194149424428049649083057312856,3644650234838908665822849799257,41216362200273177183272971102196828,337644682622678749505226878858565653599,147387618400,233962301564954217193286210091148645475,42269670743487100654289191162680421,146314007658,139865003115,146311648368,146312696945,281811264772426257750606996552715342963,142013273204,3644632100508856551023087981687,142011241592,285803329829589708031888176537700603002,1287211731688800043706501192404475069912759643485246588,3288099320137791868688260273277,3288099321908733349556975441023,2991094064391856910206391096449,3268289863133344097525284803714,26854801702185222375792807223039108,304677643984648196863726726,28337441763843861025928,10397551317006367000822953176407099044461141174114772587660,37929982867170267763857,249914984615784381850534671952799077523,212692057929625910616795628322530792624,233962301564951795799709967101868381373,3169281252668872079474821174506,212692057335377215059369014069516309748,36348613611995264012430942070117623,34401264525765547754731697400452388,43162096766047774152942870219265320,2308641084901010426155525582032168899843370,751328401830199965595201289394025873053751355124290859,244597423605431251298635693903765214508,220668398865760987745790957904384791854,43242750948432238402841872903017776,1807715528375983369304425462182405211591989,40242836255903469238386607995000119,29858083935000943687662457752917305,285803329997958015855437189731939980603,30830530399284353119650688324736316,281816538773338266188432059822844941629,7413149764059326369657191947515857962233249698427220858100341901211466670464728737318462045045134579341006144,204715715329584574506237204186199102788,29856945013239396743135804331038021,285803329829594543882776625237187827016,297767842154862020708585894520412968267,212690516010896621932307325074059302222,25962722349988821341376621411571025,1392044020744370391446206109339062645554961744632816854822614100532216951439254603508209144346669162709257394185121423945654526874963,244597423605431250413191978365706736982,2341300877963929563555027474510490168104279,2003742094175831478059071972453712238384475,22717804197572706780649241734026588,25962752089568706389893164498195808,20743072342043673864695520837386038360581077006278401755315121955776693568483891056991770974088833546102439964089060615066978,4912455596463784758257670165860,2341300878207387803441047987334787848639848,25962682735907564155164629111149930,29856945013238511299404873109771627,4437082994599965164110731023724,2532091156969324458973786920385132105512968524246577529301241873970815447226834587332229954545705074856993046881991464302,2341300881777161219535163002771723456517487,34887794776707811614253449079100785,25962752089563983807211123655054707,4536095224758220198756466627956,40242806545342526425218438690805109,41657524977320113908159717963498964063937754142074,3961659608259324773984574608765,42594189297145527381072347183256959,281815565128544398711162796566763541889,35374632025900666463176820036081027,904925508308141388062141048328107876471500476951345114123027968932307913514418441987059838424607418291588,4912455596463820795857493038469,329669314529129430118844100839923422599,1916619174338915858696245878534242788873609,10220392070031541034862851487837404702001742755026350074462013065220415762397465474918591289861568925580989834,44542568424457712653901311507502476,200727545010123037155373195676716569997,212692057454248473050364196373801211279,41945152189828673927506035142104464,372204367044940739490769006057225262483,220668399459952862018772237913366631829,1807715528375983369304425462184607456073111,38133366589275718217158620500137369,334986226591504507170974256626002564506,10544766670265815057580245487241964792448763014180277589404,220668399459952862018772224714126824862,1403140792473717990605856305879029118419381591340283002903294165462621480868654931082043512740038343877427399277168272873263913833887,30830530399281991810323858977592738,34400779250852148744550678072137124,200727545010068633427437175704557557158,10073608158608176458119758950538071137790762595719580082542807379499652698327802447202110102462520881641493928,30830530399284353119650679734310314,2911758290802529200292499756459,2373977959347879584934389398718513078212014,3941850149484205748954369037743,29856974723799453788243500499113392,200727545178486508832921899181491557810,2674044785497858175912212895155,904031575804392245143645056591249485087655456158094773,244597423595537402833757533893366814134,10073608158608176458119758950538071137790762595720182684309404500852980934112430383178055928585189428954731960,265862475865002157194043504385235359164,2373971972710146969380657711216042335409597,380176407275923842260080016913644009504578146004178366,289791419692923541869961864077247124928,1807715528375983369304425462182401990366658,10000216202897295177113872356425805971370703660094941994679730194258486316741494266460673750083439184533067204,281815158995077412869076046160164296133,30506011848043778158188776342066632,32453915510862602248077773164025290,34401264537855543892709526683784653,42837340469862738669863241236420050,42999599746691952033254819246708179,43486615319706200879726026239841749,10238740058959461606955738054999821397528115274939696323451913775935511145406173353383151438286449931073426903,10091956147536097030212645517700487833317135115632926331532708090214748081336510325666670250887401887133930968,10055260169681056893392532057913056057949821219834980741649432326403772465767617901854354195358082201010378201,10128652125392739181764078326562722840055311299488365737609035169264153997802449415712594789057606222980126170,10238740058960262614321397729537223013213546418968443231548439433554726295854696686499955679606892255934748123,44461359499843887198057040104986076,44623698062872319335597100512646621,45110475893359959425771834543511006,45434994447018386152554990564087263,138791065056,138790016481,138790278626,138790802915,138791851492,138791982565,138792900070,138793686503,41944676733798531495709248820712936,41944914447302065171209562179835369,139867362794,139863954923,139865789932,139867100653,145239021038,145236661743,145237972464,145238758897,9926824247184811881376666413238737573579782436412810090623601693778889634258139419485628915063472837701998066,9926824247185612888742326087776139189265213580441556998720127351398104784706662752602433156383915162563319283,146310075892,146311386613,140937827830,140939400695,42593713841115384949275560861865464,142011307513,142013076986,142013142523,142013208060,142014453245,42918232394773811676058716882441726,42918707850803954107855503203833343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3322073407782294649565179517607440553984322327108627729501733159751491143346913519078106909484244178636111483058974098752912591422963795966253526721512324271467188233770617745658123219775848345199004677177743618499733583627782764851108654204233482755732734635720855184086297593695047793631230590175375424258155631386864426560453212739365325333492603891751818933337402088052391512943392768877723191061643460996971264062351678507775401512732478683064640761749597004882389415857132277980577180320089130649046431780083255349255138929346315030947916217515616126373189533994970644665959523629832147728117906779155611714958171690966292269015082501077883044059299111902682422765570703198286451430672502340248479217650726694928393280265068389035220987744723691358610675508782933317113119960943368882391703477446755083120693291649550765959861571424339057633621672602033253733001813851451594571724108982172969658544570892179370601597957248783036953336134467428541614241501037282068392572707963980320518938698619734666388746039021890214384908661204618878205492311399747842063777073715382454822469996282116464945055170889723945847518485638445392064990303689684443888489669047698997925231667784789513435007293814470592354692640715053443394716024409370752730596947117538012654920413565742909964311821543159812212805701033911102827156800341666904812724442079315693267879281519958132897178999965004222425950171479452436006325350900896206304414784370866393573070319565798662812228900110937212080317375964867808170292558066938968320894990984747474905371302255289420671352975182953729256091389901508651558069357809627664715741706009263786475398504318892219948576103210251375339258913343084846397598154827340772323033957599325053840513943488405846035571175987711794564956404626098180972511140556525923419483735392819432703541753477387211172110641466957685182811104227097380296668146014483567679060027446931095360033027066174400090728945135103162244285845877104978911892165691911618230600673729803642067030333575616481252599467890556225533651405900389399571093729661753137878908015438141815950096871648164426417211232671413607137356550676610157302997182551732228785803695970055174448003172342967682583996620297162381635132911286534474063573682016474351986309646443049057896988577746494705165381290763776266437656390561338873755024613470248692534479735398779044591056178123087645541680722600663092832731113505429121133979563213516283487727828082069638170778917596421594007071051523296851401763192508873534578501692632781035186068659507488474788348535020138127912220230265919472703741241194429559266476333504794731069580500414716287956217189091700238689950251188664480086290590005856839313508849630471282523222363525814505203504960716737093607971185691209019843635573049515467353018803929468863001284973515455641623797576170519778771431661050704357682015801490853020611732223847908561762886175079542217584675512364686018297874135277233540821227783824650991419495655366158225646729825220907510543409524336527057987505056407069841480454856204214710623371777117854809194961894532048404530351914002028342471477703410675888652294756154756918431734749858174649641730432257374571849550417959274534946724688991407088221345147761799552338025891623754231210421402116179544090803653278917077289944410241438145944020934882091935803019160000161585062844531653307888763637920813455377666084596179548246451675459247442405916107131741110537636253559567209615429891470827935516172610695250973856459902774048058219650844885061907030213474011341249962588555323530523621534550207321080913102276099120298326728219852880494493738714608966536293478662080793026127653386115502505139742500034307428205899573571487284)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [143087670784,143085311489,143086884354,143085049347,143085180421,143086949894,143087015431,43242988661935772078342186262140424,144159053321,144160101898,144160364043,147385390604,147384997389,147384342030,148457952783,148461098512,148458739217,10147000114319858746491305219187737919896252675372965078502410222360034230362633961060350696162044903611242002,44867086978116139380684467528078867,149531694612,149533726231,150607009304,150605436441,150606222874,150606419483,150605960732,10293784025743223323234397756487071484107232834679735070421615908080797294432296988776831883561092947550737949,10293784025744024330600057431024473099792663978708481978518141565700012444880820321893636124881535272412059166,43243404621879115461828206064211487,159518069715737120298897820064782915104,127616597381139409817474135336864093729,167493437809288859307717168816780908066,167495384920639827629739691174061807139,42269611266746657269405941041075748,43163225779453746131677400647472677,151547569558994949788781544544769545766,41946301012693421259463800241985063,44217594224227918884573400583509544,45191149885203199064922868645238313,45191169694661974454170502289364522,45110416416619516040888584421905963,44217990394058842542234905365321261,164843419934070030979772996301038032430,167501875925639862725580610421598852655,37192095212952838641201,25963197756440607443559670334101042,40242836246231619887554211526121011,26936753373896771997326899487872564,904925508308023238483543938905744380155425988577541608654826892237727865046963957192195073858048654644789,36672854840490146402280107889759798,5031294213900534324130001360439,4912451970867007620265117259320,37159692081219339868212979138926137,26936753373896771997313700248065594,32291636424574613711617968346076731,3169281252668908119266956416572,3169281252668872081673844430397,4437086614293784211702045218366,4437010451524426632295009490495,30830500683885788332523516058834496,3723878398533908730527935632962,3723878398533872701730916668995,3723878398533908756916214699588,5070913132336810622118589896261,5070913132336882697304813868614,5070913132336882697309109884487,3723878398533908756920510715466,3644650234838872628229737813579,2674044787859293618926168249932,4912455596463784758257938601550,2753282622960706511864854681168,2733473164185317259833700914769,4991683760158784831759117456978,4991683760158820860556136420947,3723878398533908756920509666900,3248480404358026903089242707541,3248480404358026903088705836630,5031297842006212819711761978967,4991675297235325671585865274968,4991683760158820886948710454873,3565412400770423373424913290842,3288099321908733349558586054235,4912455596463820795851050587740,4912437462133768681051288770141,4892646137688395506226247964254,4120135278462438794664872777311,4833217762395335503453115127392,3684259480983130226464554358369,3090043418600422826864725464674,4437086614293820249297305212516,4437086614293820249295157204581,3169281252668908119269104424550,3248480404358026903089244673641,3248461060364195340917863093866,3248480403177309174984658392683,3248480404357900795702069696108,28559851264043388645279596993844845,41216362206317068411627154429089390,25962603507745050016945417319618159,3644649025913053013600563107440,36348613611995264012428742509991537,220665883688486002845391156710414390898,281816538773338265745710202053815703156,29856974723800339592255804840253045,36348613544294680262278551577204342,29856974723799454148540266781775479,3169272794910591342927906903672,25962722379003041012127721604519545,29856964829951874714095794441852538,220668399459958907385740074008964404859,41216391921713714539212265485670012,34401264525766285732600836907079293,220665883688486002845391156707193165438,40891873368057206489992163032307327,28559851261624356414445016544876160,233962301555043439782256570371100022405,40891873363220765035519318435796614,1269232338501753784280145374108639786889889920920589959,1287202962678927056298359362745851655836206944544626312,265862475865004575045682733644121642634,35374939035030261663501614721930893,26936753373896771997313703469291151,233962301564954213651403246153889748625,2341300877963929563555027906908830953805458,35374384433056663332731560012682900,36347989618887365047954577283880598,285803330275256584802972368094839117463,163707095676245912167820605346989001079831575926429,36347989610424589072672802137446046,44708187049895504320097193165991813237470865055692562776534019103865266929699674629765508866219536186389840503333554856990371,82372691310027218304327802221491372953385387785922876710319874841517479366194996500748067983063658606698437351077,25513157721147634890832986995585722050992880147189117816739499,157130338340923956260304210153492876997173915686573,169926587529702868930129717117285214965639616750162693266824172944590988792645331387854830424964362468362806028058627729709930160,372203474579307724337596985681841821362,5531221893601067047596593882825090231511881396,3114405128403832712753000328021233302698056496500839651001,29856974733472188510733840984479418,212690516020836410021178806148493481659,353584951541336113086410922290035365565,163707095806914341065460975316924850280854010992321,36348613544294680244246560344676034,10055264656552712693928236002875036744645302966703666043762065035516132725135684967573430633043990369373066949,2341268975356205881830385713793776831862470,3961659608259324773984574412487,10055264656553346969894259224476690323116194371600428961578737585418365801459681339987500542720868106180826825,36348613544293942338457013966608075,285799435537612702230394078295844394700,2874765254821437176441764097971618922698445,2341280274929994897358997897899396608464590,372204367015233805325378681560091399889,26936159168723281982628836965652180,233962301564917944105729211220783797974,10544838505996790878585371873455051089480949450164382471895,26936109645077081523396694264649432,26936109651121710621469840138180313,1256565432829983315824511444883675718274808695639689654254920689891943974326363670708715044247575623964379,2068999877609126981555367684919829447743196,1916619174419807806578237947275339799303902,265862475865002153651944363268621473503,281816538684205374434173162794622654177,1238647474892560882140051906639128164049835531661812457975720777084233639356922383145668024301402767038179,285803329859305104825625751834766808804,1341090720299871455868478214488672755377476238050760422,233962301564954213651331188558778078951,372204042546194121397460360335843202793,372203474559489802933572223882201470699,4991680133381362016668612302573,265862476172013705378482625205320029934,28559851380101300345963120616806128,904925508308141388062141048332631004957333140835078355724929840332826272290420026519851150299916524918513,285803329839493228493781202322612229874,36348613616830967308897256181634804,36348613616830967416983647238526710,29856905399157254167244872430819063,36348613544294680244259755021211384,233962301564946960096377471987784619769,25962752021863252519134941309998843,212690516020836418285482280756957943548,36348613544294532688325962169227006,34401432955729326045929113350575872,337644682622688423272516633379289798401,36348613611995263976402144514283267,5031294213900534264751002130180,30830530399283615051696364278159110,41964343434077515671559410883274785456876090745899158254309677809013167880,40242836246231324307301269463537417,40891843652659379770786331343197962,40242806545342526317200218160273164,11330096293040006539402480719477573655202961165,3723877189607836898926196954894,2532091156969563000748628378030841076775622617118144081093977815936907481935295146438794651108928633191444812402367469328,37484250253795317373508972888430353,156864157617870762744337563727712851730,446096283949101959950210837,19797969284462789248712895581132566,52093929536524157818650,244591987919657471765212080543328802587,9927160216279110992074003200939140523168239768858062135063283346066922675426074481421789462824643814700422940,29856974723800044570495402229896989,244588336937369965121498335071832545054,218001829662727834747198721987784578847,26449272401930184010181749831210784,28559851264039846780347651235780386,307070978079099702552186973643090630435,289791500574969112473386972039515608868,2814900155290158355559207658944893569799973,343615741612568149783125404800753407783,289791500535351403996074101564446775081,10055260169681056913762891942704375410469766814284109913927796216741080669351453661516516084065118529392285483,3971604240612295381216374363949,615378959296248039395661616,40242836255903469112283620210808627,249905249059174629048298761330619094838,337644682622696886934710375181049501495,3836087548218650282393803440915119821295818553,25962128096455789640779783964759867,285803329829580036330057194135986018109,36347989618887069809970807240136511,40891873363220765341772897511544640,40891873368057206489989958640244547,676054403464321915237341582427666325559431268769077574584154176156419461499531520969145551167075548610545421203871564,36348583901434321181318742463747918,212686865177196978851373818865549481809,200727545634048443732645679314963470163,29856964834787577434037588602558292,22124680549787531966599505094049096421189523289,25962752096817538850997489246410587,281815159094115033863545688613008447325,35374384433056663080426609337603935,30506011845625926320801133582128993,22717804237470210811408947867817826,36348613544293647100473243922863972,3723877189608053087101741963110,372203474579310141894088338353777874792,30830530399283615249872344632399721,329669314529122173022133540928552867694,1287202962679106736687261877917840783126101621098420082,3723878398533908730527935534966,353584951580955029456525739244800513912,200728924847881181770702995869718222713,353584951561122601090581810463697344379,2700778631159290431109806842722149849274241,12163153803728328577565910284213938512085850501961129138054,22717804197571231167230731606038409,200727545634088345368512906759765170058,24503042582760059558288850816505739,34401264526974473574346300805322636,329669314529127012266628384449852905357,29856974740725743986867969826723726,350936555684355638941192705867319154576,40242836260739172552926703639762833,25962742176372263093350481607530386,29856974740725743986942745207379859,36348613611995264102518327780743060,4437086614293820233901189404565,354245183993957794326849152608494524311,24502874167286566609022247913330585,289791906767859638938543304787067803547,25962742176372263093370273354127260,212690516020836410021178788556307437469,43484089617517742749910672974078077134029203806113,22124680539817591831485038769703506774580434850,36348583891762914624417102766184358,29856826167367962083766625080088488,10055260169681056921915014919600821105113060355772273830734200101212914216670419483702288993820636922432264106,212690516010925636152086164764332398507,30506011840789337598627078824826797,20908427126314014056412224558372381876460288532011400349079857339985936716568837173669813834717315844070095661225273612375982,281816538684202956582497904731738085295,281811994919364948582176132473665361841,265862476172014913714006429475520649139,233962301564917944991317048532981880758,455767690506018993347860409,2703702151933648721566110947258,34401432955729326045929121403639741,26611551472500956462171267321206718,119486948828111666741996337134851976894393114406969065242138034652398795731649536160253425706846459841,14385560398501514623866815689917297668711983170001041221575168114047209355419225063894315696723909,167502038204720104756529083238304880583,2822747676028778627555554576024507352682680019945141358245298825736137129970174621071563640454159583117438415392429215386369197152203,281816538674303064078745417750848739277,951960147893801943188699294726367296450264907212185695735757763281218565913108456141124709141465950394319,25962752021862366931282220647487441,30506011840789780320504644432992210,29856964820279730161315023364265940,233962301555033768375591571344690517973,233962301555033768375573541551139198934,29856964820279139865504664390113239,4437082995780556760637812774873,29856964829951874587979611712690139,291120890849837898483404235236615854044,35537218124944732582975341588060126,1916619174420104949667318487802591889070047,233962301564954213651421278132237015009,204715715834672573900997489475398572002,36347989616469661018706706166716387,29857420400348812579478538015905764,9024387417154507341956026761816018508576251370001918859238,30506011848043777960030392468412391,30506011845625926320768148233295848,40891804034951787901631408023181296,5877966123618708124673483716254079953046857996860332274122132233689073,157130338172143902267518732275659071711016882804723,30506011848043777960050183677712372,307070978049380678980864491054208325622,281815159004980933183323050765439997943,35537218121318102842192608975624184,30506011845625926320820924791429113,28559851261621995177147189905332219,904040344814216246511890287541567807235314452946687996,253903155390880393487528398838243989502,233962301564954213651349202946281674751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10494603364031736763877721146776909535770079527815151462883587732209850209492415010628647923172566766866835072759177826891737026103974381482840392525642939979529072571175252906641175944990142753873245426079873912586066414110814531082995586864986009126575497005321866838926150653332349378877012757744748572994065025758223098581764666224033772781652646973113484446586004261425073579509622077037415672057577142717161022748731143890821858546845849283268074038678052620955275028426391147943636299588334311780258672493778922793142774617935495798012339297828156589258324897934525065254374237336300424756758372849667539411161776175528899851613273868285588598219116346357881692764887424273350104459558079966905015696129516814607495520812336320265300228935225608377887585077327168858764891586428440462163436081246749891492284714971206256847399832138928678111118695598147573286276408334445379119661013780777820394866562490816227621459186232971332408180513222698587119489759520492993945124916475771102238354192753062370315921623800325001774206203044501065418695539171567889742613637673016405702071968762912159259165517118819851136419099325617503848572596405557351535255341724873718483740085171290810244508625290811872046921304248917820247954727131025933223588414567020311744026414021901895850210338879273405829183683970960468003153049726245203147422066625320720957183406116902479345915261014876378832279314258129808759349732732834041436230637999656022471565681213270042976872010870629675177005277547735638098632162101748975871694944670240174982616419248540426546366317279635370588379893768837316413629632008273869902839600075481336148218013070382724991919384218880755566503527321659273856918495473187729732773025041768697104316167049780927940291074618379263361531608692174731271118642539856042265879005876975466657311029957398002289535317001184168536303964792756147517219186759093068847135991581316431116241823183428092891449020708882220093486211785261447681293250358769057111220873483634595971068367759054124808639500033713256234838486749162594259533284199786240024327454113153950025500488085896499923204093964428144701252337308990088343896207920842118537232106915927156443901995486584395888824984869664173767504855706538327803284094599269426505810079606753121288445884853947947931745003006177433474787284730936542257968190590356016006206842219264035641126626294732458603093448224854165856936241184381119792912355004115665603716716657440114017910299858117853095071568228944393583316003608985979289783781814889027632141112816775788134499981460929064790422827077418490102469095899573528256681160782640117183869239444784931882901062044239378727265907734878439127222576580564477739379070167406876979160600876139970609249442878662201504467330991191134766208809316082071885671753541142692549876789986417980013747496208419202564180446944334447411419495441620756989657240786249824550810286289946646105598397364835333468206381455187422821105476238275231212399725252212256449759212008714752220139745374569834853955976626252896310654569798383588788423061289103576394538575403489678221671042861843256511869427143747812745331223708196369218648209138789660063462178291381684739013656432448735493270719675161089436313096783742472052409290873388597004448087842293364937228085450352840234711763089321482374653892040057476341312020528036149667655829625957865817246790009272650162787003826613716450946985468021153642772239254549459184517239155579775460920458065352976000933896938194051602195922253608163621446711639672792665094117140224418822209510162420580060632760518225236816260722095223897623933503902856616816617817524440482143267957283638086691584022826814086157133066088692221438939833326789557971662919352071806733069859803070964457812782523156511398335568462270968018413322356349341738870772633804618576899975414007913497697903016479649205399820738855486544194896981553906655867977044677741123595241272509543087194308239356626127494308478425429403526904684284832618533750092259577582898112820887889294655747878931877435409333872547065261995936598354188868505771096424115835916340575447543045819193741752795446801585036320788337407577178653086022002193532538829304707171320965012815207255653089027405490047805333404387058)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36031625721253419293084572189515768342862040624480556807555670950056859115969764097361999576776049974161926448170234255316996,4991683760158820860555331115016,904040344814216246511890287541567807235314452946589706,134472424053356799471116692638978624781721787176971,4912455596463658604682418624524,1287211729547928504647561370817046115738516938911127569,2896650335486922270927977336381814061733906,281815889647099267244372945263656179731,25962722349988821341376621411342356,265865153450081387399248813215248291863,34888101777375073651259213396514840,1644360053834293272560606662344696660432921,20743072342043673864695520837386038360581077028516815600138193185157057574973345857880850571918169719987687313321189366634522,265862475835275876673440246468148992028,289792231296310772607553017854593472541,4912451970867007552095396337695,212690516010925636151978058582066206752,169927248585671659178728648871882831367039992265605987169220356813227487641782398805016465078758036554969729908152606868491540516,35374939035030261663501588951111717,2003795266946496588838275863450103894022187,285803573386873259675482277098955413548,35537218121317955232211248051066926,351586728002387962581041538487933835312,30506011848043777960030401059362867,3248491284690277327364642052149,10128652125392739210284074572068438954559913231928169825488081132301471046314137395449694714448100215428290615,45615444407965083192003281723656380877323573687853721485632513836586934104509061819497116240840422915308999095634836828264506,36348613616830967290882857672153152,200727545178482882498184913062997465153,13470597561009150779865771253335516076518250562,265859879686846611030567468710196942918,265862476172035466043487901105787508811,60669120550673362361612728829531975455426396494750276110096460,54455112777958980425805,484814970777868088527394895,19148456740462739592814643741038672,21905774882800077508576728058009682,26936753379942138965160792841164885,26936753379942138965160789619939414,4437086614293694133112160032855,25963197755239945819331059543709784,4437010451524300507314308257881,3644649027684030448490648082522,4437086614293658086721343985755,4912451969686361943163406817372,25963197755239945819309065552828509,4437082994599965161911707768926,32453915507237153225034192329906271,5397655544949697129464526444642,5516497788721093635854842370147,5120262671966055852052971722852,5516500206867916803487610148965,28559851265248772473837299709253736,4991680133381109777699910097001,281815159094115033715935707226313070698,29856974740725743968868964479965292,29856974740725743986867969558222957,28559851264042208053658877703493742,34401432943640363051731204000979055,3723874771756197669658719721584,3723877189607836898917606004849,281816538684205374286563181407927277682,29856964820279730161315023095765107,265862475855098636879760462186579236980,20445897028229885302797323232221301,20445896999212123640973902074779766,15577564092362419610404890259658871,19472222495993072064118043697125496,19983776343617473274591194992452153018038884474,19983776327666737325172204517606521071232882811,30506011848043777959997407119579260,35374988619123491063346348387080317,265862476172011286936547585587996530814,309093158809761108489822800052592904879836745253679697399167066736919236444671529476890874206868866878905255532763264,5308116408388396331776202835703656451886127234,1484759985806680734566151157740958848232116842340292739,5568291553706675194336338101032273056313912803693412506378859917764805151633122080412609973383475549517211484404453021828,5457542364489197304699364400145484516895022342334973150588622509602548215001194763823091490479848634406240662294108903557,1287211731689061386545984753071077159515751818330380423,1287211731688832716795413882423629771671471279035390089,41964343434077515671559410883274785456875522759202093493273469692433209485,14585809183119099944091348974870693179455986718971977418757703264780542454711160115458968392374414,14185311613883929303642282404963902157967979621030105024392632963313876256127290012329663001073807,55635704398676391729296,26773830569670458164952863059581075,3169280052007283877461758482582,28559851247114885305709853414299799,180784175838518508550489500568850274461,117320226975,25962752096817538832985289760184481,2373971973440353332822661843203198518171811,26936159162678652884555691091957929,30506011840789337598651277476894891,186104251986503528821133269484504783020,186104252313359593744520944820638881966,281815159450642974103518793608595773616,43242770778445114142980012639426737,30506011848043777960028198278011058,244591987919657472651088220817162934456,187094868518552987273911242206696292330625631656121,2896563935017990779398043879188531699062970,37159692092101738279995128829876412,36672854840489556052283616873846973,26936753379942138965162995085646014,337644682622688423272246417401647569087,3061330624213517368621284258772030942766444208041638685207719203682814748502251623576672058082226466631592341053594646227068763314368,281815159004974887521045105129060309193,30506001937268728167679700815878346,4437010450491282843585693620427,212690516010925636151815924593944467663,1595471651057511637145781069908116348316134054427728080,1524566032273595368054529731136138279753937,30830500683885788332508126117271764,26936436480592036955133001238616277,84329853001454326319090424264129815840975649122637548386804649307587535380488392475863867197939997318855940184278,329668097554835392978500526735466338520,30912610779272366369140161559664859,29856974723800044570458016686971100,353584464634741726735062828236680894687,3941850151993125098955074541794,354247131343001714000621606652441073892,37484250236870206307066262015154406,94768634087,348930787247542048228223717425398520040,21905774902142890748511584419682537,26611551483382469574447648922147050,26611551472501989533882590584609003,690830155787969845215352563058123317501995318855584032805943580173726935058663382816545307905372178727143894747257069,690830155787969847676009628439011732421060324362908068828259189928590926037655315027742432004670092353596218898192622,233962301555014424234258105381310961903,233962301555014423791446169010584721648,1921986594551649649267268345641602916653299,183441333914373557670151563539707468020,25962742118342052648240021454493942,3169280052597579674625787304184,186104251986525289929022537142123075836,2552298231388911267206907158009043582650016771189937329940054319534062474147116753628583125904846028214197904305065367805,73348596419527750457603,1113221769330701625568276017166724192639748865265420150331179372432770634446636689382949332407540674795786,40080557174451183692190109838809355,30587973412387928988779165713176846,5527943899060458343081738884563517682266344244631238907797987329752803618041904616585325445600646423450882629021549009168,5538024655031468691273321778542601254343830933736804674397862431276174591585877665804641417328589435203828889043916626193,5659073775682059169900203396513528330555290765183569777482767771315118447040008598457115479356386060002032521212953434387,1643333277851200350167818181110087466559919368892455189,40288013329350044784918,285803330275256584802972368094842263831,2308629782568823608051042648757317378775320,281815158995071367797147947480680503579,2341280274930123644332304671070783234545948,11330145295695090796410666288185233365271648541,18824324433768419273541641257097502,40972884124328619445145770037745952,281815158925745516080961155106438650145,30506001937269170889504483959413027,1227449298895594809777959798533800218775879860986432514541301033566263093228116152993125621223384941140260,36347989616469513300632329734068518,157130338308266154443240226799142852143397593159978,289791500822561956476607513468725762347,3179183572912907672899575454002,26043871829302538359198280382486836,47371563053654512605493,29856945022911246148011396324301110,13732465152881297704364014811889153839608921599601142274359,212690516020836410021160769756261554488,9119512734356306709289657458092402970419391560225575135067970422314692781874992767044982384368708596034771257,348932653486757012514218377358037031228,281815158995067740428888890052562917693,25962722379003040868005932969007422,164843095365997562055793276340720113984,115656872675160770563410820334525126978,13886866884162012699602821445953474512914357733028614469791198663021252571029397856810500770953955985167444899265480203063548880762586656358512793923,44541984052677983956524303715146052,14986306752354270584540415544777484200943993816913849813122773566247208653295030218588273783675208,2703769857682865580741826779466,30587597048392841823832122020239693,133427599697,157130338095914005288192672682442951706350217075026,26773880087272767449926807406614867,44461359549411616743750903688960340,2248356640289046589891889731925,3763488853013203693685460867414,25963197755236404044468907309570391,10073608165444570019856343849992509952202068692380588831979588520741387458246367060037798275934988457592035672,28559851261625537006028333647436121,3288099322646693184499247094106,30830530399284352705286530546440541,28559851261625537006028346532829534,34888131550802225155689387042216287,1486422505706640579242003248976725815695713,380175675588462988768275641928414807704264011692480867,135891329296597223263106507013771121745032939577311139767959678526661812584810917337614513982564538724,37731208597856150637034811538319614611389163135509528517669340919422173344780710112994467822225509080279275870565,626775892526860416468687457786970794194648163238432746794547781596027598323148734497708659329661768678839387104549222,87588520700018228645897998331171190035591585080974305145952615,1125543340671128423985212530465956086749541596939688297,15746111981151217004351306873393275298763610479,102317425452138002376975518778592140233540389443952,87787542897,26694028038038880557350242817055093,618765963201317708668798026772657957079219382246330360826515626360,167500740358316665113709812973046536571,1676260544721728074391595157166590254937294052482652540,8239196749039755614447193421979330059602954248043321019754283654945931930591530365515430533264388608714414464,30507170559920549075934712162982273,980554908393378670689491458436,167499928180405556846685500115184261510,13470597561009150869015588264451101484585687431,159524560086853817837866151363186268554,234622859526584358937813670010551048590,170161711596484910754253942039917304209,127615705311688316764887603774697675157,249905167909731594173447424219434097046,341258444614200913996833975057638725687079334980983191,26936109643867417779956117622102425,26773830569671196034715811441645978,282480259840127418054408643319870986654,307071221468006483743758749000073157024,1069699889406013868998261840291,9220546881463655332781119686985961087558677040352052681127,2341300881777161219535163002824525784455592,26936278010966315509361283783072169,835991849839025084484199484536114397253372557699729398677564823979,154206026214182859140728755763786553772,30506011848043777960050192268564909,4745496987223230417133649021266538436152844566852170083282773814122927,233962301564917945434092967102612150704,233962301564954213651403263746882574769,2911754666534079754208972741042,10985832040369214034162916511639218165152974542162619472308,3179240392720226253803887204791,330332467688374718072334730655377562040,233962301564917944548541147568424262073,103856217867581424522463737713902342651320371877544287969548731,10691527065739337662724047892049519300285565471582461368764,1644411893807714120905638920900926028061118,3836114778784994564571212357823830638083545535,1113221769330603846348835138920962573216661675761863639413983331703817551887182277054133965487520094951872,163707363317855401759698490329335854922634412595650,28559851377683301132772476497959363,22717804271320576104158571121613252,3228691499240032483407235750343,289791501119667565757524818067067640265,1140098706236692677110569838009635382743633451442773676768048023224557237199689476850299733293176860514763,50420795537760240583933042384109827473622100230594404563622348,1592496034749919884308940558649428019412092296559892945,40891873363220765035519320851716562,28559851265248772635991076624144852,5546282107422468722870373587413,233962301555014424824607952337401551318,233962301564954213651331181950702229976,4912451969686253803995791792601,102052728748730730389484988403577081869418717589697083426511359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2643205611490173483361110612631914360610347664703378910416979834907648381117196347572012038886351205506303407230400214909759684674331497540642014424280741953926652533604528053728633797918551088341803476555119906832440862084499322135938675159561640293252300425665253162727770912755552030892099560950270034265041749002065125620160919393250842906866439026246965334227483174703928878821791773014641686978205713554315186220690497778766763268800422495204209454666547649257523317160762813828468765602393118510479773392426680807654156123654463477428073074912018313382874150987437399615986102986578346548499019431193805368806055571687317796599355429512336951271899320797911547708488055914611595924850704615134521094641604827984960427633624173345702060888626189981940498388995851657809238602596646438492008461469620983087327406163799939510622673072310319220643870079430346260818707476842315110260901309035332975938776813389428070727853769575406588096854955638914622211502142619239458151210033750936549859640310647857974877699802654420826575121902873362476129681199419457124873251756271891790075049853631591579980899364717792710758207257228354690199701053705047706652953586480755635090734905832895267688869073258134025883733425882916951215777627595001987553652149633645567049629881486587445330911205474814196870851777627016156776355755270333120399656652874070219915640041313539199365500757122650481445150022518389702747730509525016828785419195083811325927423316271932138112715659881979435721290310236837306775687278546759640843786823191141272409068411773745788014788950149252282567804216493527360581939526870910336727206296579818361579835429930549315159488227904809580785368715439420408266237177775959554023448965572037811358717328257284458041286146346193516801710030498564579810045952617733857162340797429032497284314713332548561497899747604394758712171341990923304459383348125384707435510376172230324896258423670473997221575460890660729256784237733101079083243382597533729761603436885191455759442234213262505526460704328190155498101662308996591293676234799482730951764561508470470159280752804632518869027862660449761095189379486717262452982133748413687716180593700807194419828993148359652726486290073021090706969304517991551731876587255589084690640054683806873834406590806732372374024385446590522583086749874721425347730704751240954273018149440268376340958629792057743351177753401663286982240629226248016666767799709412110575112332574789261664581798032376367490498714299391392496758612033392656856093215165523671187930036680685671099168431628191478533138890151915900845754369275946842441758119868812948752258116754657041213783933275016582178371827404300521164054917070923604022306705205515710504035222167092635880694001806642948896259410924084045528866330877128538803441432065899189569262567368105246269601260566053407178380321291603667426396522930813707401451519173410789772208614802710672528033104782295587920726509791469119674107747268834640541293893877422915495794450143620491688099336752094720700806137309396304064819448016199990714003686042812798784849110332608954943654716791331570450539327709217942197677627827168509694072075235060531539298921039433794592806540326012346264972816336080104366970673955179088770898631003413161477806304505429733521590838101485841167166165380492061596165183537837737435427406107003415646820819522811897639248045058903851517141664478077119870884530093867979754313871666663288037395993887125195298428995905538301314575903271375926144005803116130997076592059349961176958534681778433306555838653409832789124384997243379794277541797540700867904152395232206951481574284028251769279649852316715941735605814800487800566259058110289742279498190443147630788016793534769752758650957955375958899123887901257292998156538806778418461210555201797677353626469666807634844594036055025482603831788752120546349467568428516691599234736151693718452023332679865424558391131184220058264836160916627531085036123142326243199576475404744395994794819555620491587820574158066653959435464639894373227508258577401821779860523012074467744671003030688961694273836763729408558127474)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [40242836260739172444785331632642610,1860286777875071770095287358516734359018207321578259347845003517097922302937504412,1676351158447707014733127633763733895507530537201900190,212686783750385253642010752775200610978,3169243775968500065764688534184,289791906777763158809924318839562705578,5122598870948824552263256196400397639399438817967044063767555192724141,36348613611995264138558119378983599,16950308711590272831140363584301844052973492913,2177945404801116462586411520497713007827635,312388539069637331913352153700063976117,3723877189607836898926196857526,1227448751715790842226072284996599083622646752996563299983481847468345603011882554921723143723201057069753,19472222506878865271443247440501438,380176407275727795746611374063621244163412610817039039,25513157709174282682218376104739414928141933905928956340705989,36348613544294680118145767288314566,579284300198148260721661524711697622133347725491771614724228225737,233962301564951795799818077683256171211,233962301564917944548541147577282632397,25962752060549764190503218990455503,3248480404210452950499029424849,28502225811452361162832354720013255841776448674515,40891804034950016725963358684748500,233962301555048275485426931488470637270,233962301555014424086594065402703125207,2532113323003378155070898983481634692902850614105542565382209857051654428603030764285802872404112525261715258615324547800,233962301535207383605547890398465104601,44945903644966468406768773568964820125790593194714,6179569831418393557998313121800802837866422014261127813875,1287211731421191101324133714706046450190619342676433652,25962742157029449979516414812232437,167501876113827300435873758537426934523,85175122133508940499292995526119079468504206339053162094402303,26936109630568790988305223232166656,40891804034950016707948960175266561,6179719510378454557095204222802822051478206424269951605564,304684876171286770165947218,68906775829747122708695618830460995397320474494979387866083636454187190274655953133111344626672409456,25963197756447100751516811624717170,921570136329438242433468261916099306944085352131808833627187747700,167498143843429337678212479767228652406,281811183622982011441178835392545430391,370988413289016453910574922737728637538442839016214330935274886991735179508410327409223411645564741072185531627348476827158518648,20445897010097916848299105818155901,1484751216127785373920747068845963134423286490103028608,244591987919674398055266631612733234050,340170184007416542582401890240292527427346333935354460633088562276037082323848,43484089655637344348855337747683542650656240278432,1397595451845935873290597388038997585503261952273620439484774667275363272014259839778812091539073757577982089989300895971344094698453,43162166088271974506668072732367830,20446768576709662863134402027985881,28559851227771629343926026264124380,233962301564954213651403263746077137885,1484762177390098038750675224282599693199971855094946782,30994037522091017821628415673834463,353584464723875827563219691251489119200,233962301564954213651349196348943277026,167498387371009582376651049078051314661,29856964820279139865489271227325414,564484307597288429229634509459136474294849327062871145404072717888140570343578687530899707144715255749615,564484307797549456453937643085700174519194784399437153618301128952598487058322210590377077633658122738675,16862386619890587012722365318845123537667296544229186228981809923042581052813612130893110231913678282186523143178199203681376144112190966924005239936307679667711694200290906465432171453439]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2208996932721798858672693288277019448082728520764896128563955029502690727187898236251728493444795239676685042357392618882372390756997729186497091853197791514306269217420536118798936763928925777804485209558419987363618670365184810901284284352392833023906945796456291272360675221294399166127412125397125093842336556725396452723107110010782367592301775005315858739853054288152652173929189267520040123207237053742515216272204018867210406741046136972891174673729576253979042104580289001773470851319239187039873374355131826789718699760009188233545539096184106381266115482321211756700588039214709887233505853059037996582506585171323868903240731651266603659845927445392152086697330482524932645839221065407901006876892113230389265755243200989706462614057182849063968686358631318021375945906083192878837238419931964007189703301390012086521252832229565705406152098348226003511006836939905584688704995375591755385897151503076446396214880447195403613525119171812223796497518609318606270626629720564545229158623751863146011933395202686897127361107784081842237453330931281214784178009506901031126376644595767510006295246991472750963166505043908112129728593580574381544389270609580726372401343437170588381632872432691102620529725678138104666833922475217192453890098211050528913713204757500225547236062292355095433705309993666626495162375990302772808001481717616263174310576746540652796859399723296583555934906096595300457706233374237485591312350572821412613119593493323218193217599950836680084782937641521266401174905061290011948254990428851693115711532747445398838728436453871739673505980356366163433096275441945989723177159807596860382646064661253604439524709037673741691807651088280977241287992216076889802182729502610556882310456913645653739905460281025313379151259830715307194927170196671401415022055364689183525961234250478962250414384069047271636698611874656969603635488317433745394196677513212863706979276166914910668921597402839666568085880956179392761027287913795251478526156402013124076972104027807868447048754666804615715204202824878488443907361332464085179931675890390292721974393767936919036267749477756804533306196461126262564073147296259201116571581424057711496308772631252680530468053059579682725668676922383549558020210802367928664075078788595114349998453019124006170945279967250518736748482431855411504098491440705500420800637117362006808678820474254234887642845775973900402108286623026337615299368521977314476669558982251576230524241250421905357450655292135361670445127845714839105595813737101675709444136215216387049598556465940062447732096095478751414680966042391203236419671694187206143828750869823426227986063696637705427878230837123051824779743807474944016379428529133511141720832054546402133736627136740276621743713157537206943954116753804535208952151813162685695629903864415667288400622352389388711879335777057141002083005008043898237648724340908686190245863770670659874115055420519724240796165364227591383887174391164646454660385207879924979034943873395815406080529984746192180789781028832017575456919956438882989592747441655276)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5877887139399834095167569058277644270212371261613808637725921553685563,730808191563893267392866813184177359449251737930498032840952863687661229256354919211205181692509901513051138943771380563531540103030314432906687786038926511,564484307797549456453937643085700174519194784399437153618300192310398485283550992212064185768854025248019,121319354978374359577964099074269142554329829448983,2430960849251397380952111733197464629796139082153449255554891886040827269019180313,4624255447836986812249165901526302180629622686482747432570448010998092494301903075936922327786936192167157121,1484759985806680731904611863564301331308792493756390788,4697649649855263744208190828088133191225659947143702612559988938562562498956602042295359000875604197278588352,4624255447836986812249165901489245997423473093748329155350938081219287349181076922460591499362911125906759137,2657106369450065030498068743285938492147884181585280359831602924204117769146541654405650792181545685762539069974753896346280348237928395783684900057371446441870701187145215]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 108063166574240602094384768180444702049267830817768324918801033273730444229147719303105629724611983087696318480501088594161930958670373984796875312298628134242396437158781443734071643648111867234343153281582937719104130804592625137966281097438303372465984828047999402449604113467793919556403334121078433549256359698329984630074496140370522818555528240098736548503680199446597286121792931001637949087942808431398455726760693194171852390830684556932221261790826287470966797054452427573965207479001683708804053828965547058830427899885493896746160984022208155654636621095963436159321269493235719767628800142628449474142684666007641963242701962525815401873667136357453875740254087066573135312908364864507550805747403086107799996580085033750018053449746362737028463926692436494904876048317493771419473377927981993827249260011815139847550932419248657720231925621666399165660287282677538170360692182091250484242962674542608082689363439347385695267242758260985561725967218259025011587943506557910789319090550132432344345464444870126593856767430066292882549769268850654672055950513571361557682982634727298297193353719290912727632157525368085924767838051069767322481174624161080297787631666410307751256459054043849608431039886226907463296994724116033013528381793483474312715659417335869393625051974442142078594848467652621185104842962080607827906916186783171339316960717706953025425026873728190590767745996956017052205275207763940004703203890192017264891509180487208755036573924814769598077818426657453252017799046706135014226188447185546319175993683281255085571606711167467100155468389889054732250580768740017054690496387798924675138845196689320034628745334936513543311219850343480680240562344768476791085074171677325731691426455787247889881107785111801792082245784051872679500414630447817327174150054439361624746206761799923610162402514639882935820281888813369512215592236335138006307798158608786553188693421152051782805182042549046786481249929277945617084333347140569212918504527186405541032380570963572947040189298092612381493998141926673229561414962233807570539093660769135247491138415816780941553772278982589729128258404499567702230789522604514244745782671859337342935804846540776394875278647964550064765863376312791856347020838471126686675723249832924030553510517542424210151571612160327018550003820869077275457769920048598182483554910923579796556029456548480900620482212960048736563004560502805662584622870437740819329123151766167247320829385006618335629924969650846514270903303050020391679414754151372872988536176440043363533459790974441565014269601821013427780077731900828220016490066883901194456144970664779075970080318994863063519988781137697296770758602558915044060374587308838584199438339690114708203207737431667373022435964796926000604508073124585852)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [68906775829747122708695618830460995397320474494979387866083636454187190274631773878615097514246905493,233962301555033768375591555938642796182,5268819102129108300886286179992,281816538654496022417107622021683224217,281816538773337057115110561200664223387,29856964820278696837386727805329053,579284300198148260720368032480215871863141414602268146634802175649,1922029796976808777469407530100312333360809,265861258920425936322660413900134555307,5578585327524833078577420722447052096085697203793190931523069611068522206306938375473666970628267182149453860645928246956,5578729417113088818341777958028008253497969815948275666040275463360935089820272182461254857613809446649454341426541829807,3724005336630466009931435384496,680979654238833147563413766837134858847898068136451930957472168845944566799663068053028581343366797601752538667359921,3268310416200443119517873315509,26611551483380846044780974320131767,37484250245332836636206585845587641,204715715834672573900997509266607873724,3248500954916242623680628399806,289791501119667565757524826864502841023,4715995396304378732523075771820423661308507608517861988391155069582991791710665474714737246434329098258063040,2674044787859239593324167929537,4398203419781875628789737959826418382003650298690869295539618229826899533695579501344122995388998826247942885433107652290,353595011656118440685056017081438379715,379785911385652039044756419051694080712173899537837672497984500391963603849700575675765132697157458955630825777150194694719282887,3248480405686282557185776164553,233962301555014424824607952324516159179,1350368051866425851465095397229884341657296,34401432941222511394496344577285843,26936109651122743585088175274860244,233962301535236399153384214796618800856,993848156205877428237341806108847068824440280237317851,8141604117561072452095147665946212768282986960629084036830,562238001002685590428525083565251720201693290424223597622952068551599369486578295012044758054383690817250,29856945013238511299404872841338596,40242806535669791144319127806844647,12457464818379631884300172095346802401603737879774348451562,307070978079099702552187046210858065643,836006312281423415396679471098599787358636996282359218794343472877,15700944276184561211423935978098666178798722801,562241829125464863223531615327036689849963454603082920215145469117866781460010564908069313260546269748978,194748527886597060954438363504550474099199276326644,25962752060549764136460023461879544,212690516020800142246590349681066221306,134472424053346829530912235396271729664673727684351,3169263123504034410500541161216,29856964820279730161299629932977921,4715995398491629457306087696192925888426128973871031419284367506008762398120618473914113169657842275281116930,2727453738700864805441638006665996436928333061621610152238625345944601417755205387,2003666992550641086477705107862196843880205,233962301555014424824607958922659929876,1916619174338955504212083240022404497940249,289791906470754029510015992413751484198,28559851264039846654222670534549288,1005714021806315858709450638731119997084813490018072577864405787030541833656512224782771257865331317776263,281811183622982011441178769421579329416,2874765256281948949407918106289586020097929,5124461198745517434748888333303735638843272811435832367953328157526552988354972943672566729742436216371600443054294671242,4605902984340996306743867862366709834290906173475537355728350996868701951346527625197966352090169951519874955,122767824927528791346368486173232421519142271730721750226964165282404342631536586682228344320625319861,26611551472500956390102677898502071,1921983935365441812475122746504782826020793,41980604920858869722018546576173475431157692074457968171361239412943692498581224059843296359875663328579957383464575712731075,13384316475413588022744149265150320114991965425146360235662492360380543858959549806071052218474436,1633827694752635256682635408343544935985661945781340789754667432819182803701331630995802759110,3644649025912854795834472439751,37484279964356112486494038563168200,25962742157029449907472015451135945,36348613544294680100126970463428554,34888101789465955160890588653887435,4991680133380803528527202459596,28559851261624356414445013590613965,45191318283739038639238790670098382,2069129481395296976457563914099343244435407,309095864624435809945178098569535484973492505831644446657776098912626672911218064276211607949454007788487295388688336,3479275611749555806009808925782865945187950547,41657524977319447509379147341180510025884494831572,204621648525601571581005268208812286973050129784789,137395427328017941342563295300609867774393012199382,204621648563708544540424405741253886809805369188312,40641958125747388210002295137313737506484570351784526915375520025816440794,41524680664967839670703355742223208909153507990027688840208593217218781147,2430960849251397399053063745382322409295657136524179589655576473022679040506568668,16988794598530123786785748394311439308384029306623211784948125073580539646214380734234800740179933,669741501215052879916647627000404743659486,82973954967675393657592679790108371985692698174094079185549951163897335532166329189885936536570295957910509395935,28559851264043978941089954895536096,4416015825037921780944661925077989312310648801,22124517204281469781004442167215627727972868066,12677760970163748110652309704244770722722909933247838625763,112496354532402129203304231190930091179697918961329848215576548,2727453750627770047029355993024355239111264613439848560774105160383098942740602853,41216391921714895419078755432701926,20028078284501796783158196755610343333957836781,81851808439898134418565266854669981032391155425265,1921986594145951935965295767297415696195574,2009098880077712182611919666799948358328313,4991683760158784831758849023994,374382855054196199987828513329326919150868282176340707979610503593648055002479123317092870826110399506606187779883703736249458687]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15274581045381643369714245730796822117043423969778661727557525213058053494947983935093847796925429598746970229540952661471101041277040392517006946452738111785386164131965054620328867938906049090273572389943948320150486180260012143061468008729210160122743510198054458668857223310643900825621177583059497850792368248563715962042447909585423309285064537950397751475806801274184990023417284943249785466426688776228862198220915637401595858309992519739175242466034674979532820191365852666181636862215759045214660748146010522062260084086151308843461775250195038014473914074424295516184632641060368106904812338389177073774924785049537952638663750413893555684857144216505551686499667330349916095912840648351997256924983974949471847140150359194336179954682657336341613190007109065555964047581347947521085204514996215340909451165231747463218960307635745656532175436113406351625645314648356813708714968852118980489542594021842069400023107302749528612312112661418406567426657351018155171956016138139767158880137019147535866258921897925782985641518733209947145558260341371197109600229857638381197110868691780728240007376177675217333310332311312392467481561018983816800690684581870963856248941315609313185225712976295770251437665477834683476720137320048687075414556592178863146500641579127663028960054486278332768725223914628606835790126111299337506729839136275298668389944407280715035790414626479959388812009886261351238587600456089486623055559860246141167264033657912468683120217083069097468179136743150522916220441437861856814773502983254140638291517777656746504411888767231682988139868881159017568634880791522439301437537510284405320992571004272690816988528661456800918100172716538096555287421695308867080098296795779042364402811335030841903113549753686346318727770533824040998402026642874622712832221836352967251288785524045197814393265389825151231590506567161770856690997048971303836237310972638080239999683011007347577938120567844994130284265955088524200211149081126102108231721474358254019942182876265176694000210021054029813804611848584854502007853584035117911602335133136357371670319246311867529422012641741702541326632158931176233362489612335993979683289713539944807275611081463870050883923834285624702021645682559267644927999867363398608919617724456863127990980408846171059740712549906487361723502496897011412327054498564140905970765709927465454882428145896521644758096712729516964771042748905006994674900346107008197825099836457349042971476870796822112796941687409084646505947504626286110869303099133273478056981856898053701616838333410791547409895182964675372721227911877767115049806109575213623643560879480123273091765742374696346557116651099601927590743025397132748852509149567295098759099064621568671291869412629206877580376087159847575125722423979161486197894910467761558531476265561553343768574103906128921163062114493624660866407256473410699367925582891174692443736602144492277358692193630219260692708193670592887710797111282886673833969389372661634838561512049278806292759443098851893396011057264210989534477014133198384898004225664257924848638473345687565753119093085948377964597848101846935425754127510719271001225980082367122206787915646991953353350452194588492995493295827846858517574376031307919383648023249526204914877205214484543074952935745527629)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1921983935365441807634401953642822892625931,1486422505625510940827396693403717146353679,1287211731689061386546633809990270787535718814485585940,4605902984340996306758787680875809197663634573386311157401296346543049823628461622743036745682063778111397962,383165177276809993276484897764767451085621018440605815,14986306753848729412398496847318410829973421842129118919508771183488731354938994054321425078132881,4715995398492096716707828273609069702941844543544921173250557526472523596529826663889103427765568569979543705,117291082251855400330199979598382235814581113364644,8141604117561161720411484248240846740442281722304966795429,46359081902571649497250833530457605365778387689482302386118420452252809472845473478370043976956831051745525549179784909037734,233962301564917944105729211209777717415,5457512812984403189092615918036407940953362587301961424866140635980289395963639769832794356528331947850024853799476666562,1238666614237677099398585356701452903244161018099243037841266377467998216205197931174053847264274166653126,30506011840787271275027462660726983,88066000864186343800356661137207883472475207934155,26936109630568790988305232090538196,26936109651120529921753928060543189,719026694807556919758098026822882589349283027405229319866659429617997200018503001786556682950214701654284,898206274348655243784196664315031840521354450120502216582679610644466835370186752437438431283728653820229,5890266687691295346462842230737310048098568913174249749111563878955169737020114171112519665305569533037224266,395289106068005613389607768466140807967142575247201328017450025490511277627372225813465267440964975051132140643262932,21905774932366479032794878293680597,395289106068005613389607760316006759743680319788838534715162036660186294124376873440434944598346375406335351037469183]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2003493627806981486196260744110830068691685363160461490247351962420154922148448114216108612480061819963350188376080145727849234461610461438467405484450369758005107221940306943941304579891344998177835387664306871549143044104328069164433061736781198167748417371749920937113040579341290297707620930222876836729669181076585470966978742310705934722095592260378712956824298033745918029988071297249226897608158153862520611594516119925933122205170976253403856337832918330643968972365748581142772899392041802813991486733170922504809086357278496006311786578207993413476272237477905938541569939168993600344055801825254109116342348926828321128725581456432815333403202550766178306872985461456451867783842339251090128532496038966065426144745803846406763823335714927556542804928821731454364636097139981824886436857143399960463243356028342593540902535906919750386618648274213654166891935694878168275697892202491201630651305097632018856777612143864573943045590363166094103101481296529404972476838236611760518957629828390196179316209226463398416241678160692346372171699117600294607909335889781215900170986613556054220105799493840567039687709915754172659245054150220372899417730995078039292007419064097695267767108440340264467038802058151143333954459997322188494332862987229179571705273395803735532799300444347247048442764105734969667700339650235045862543129889095812293029889098816667271246709813323827874445989923369970983813915598196201504720482079356708252694637453405403886860587981535423046756275819399053650157269197048948220727880515003365546491682286774725535540995350991660961566492531022252638457014275255031206190680088942127881274104384031902910434481125539859395442660337307646313930174117542822618830220991967479101031207099144248921726056503254857811024633406404358014047933552574370539506204536432060617741640722721142037763710416707312588611589048432957698162529696510689730443662543868390671233642565907797711018966183006923532483421304177338175959262909596418032573256710297138378693974299781425875507295769900671587698485614095526441042274426281973244116589877573967138518532940701805045366204579381664238580831677284033148461659033050682458287598197008885532646809484305839155593220247082888783352189586354765532956375454060989786710945931841852170968278118859863123746938978310051886418716302229631711940130954443469756012780386770110799148090262876296043825839231840368159915519367290978213043660509815974864232397305211173276609010347843400415695059047658195338603744135231343059015095019965855524260484687205848192636947327033252883184266909642995702003876430626682821849969634421146295323312465621531237877567866101648654014348813242679181730071251773737373341701187486493727825863963290626907399749798184504464859713758657019583363933295332282961342473858991216711941578976784608607135661420385428969295822024741782119086868688752153264998068698043175751469501276)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5568285395790262962053011509689900107006096243765518686004181388987363690778937133616057969944558187212995615742698299948,610768827454549121127057176903620088022651356876475572201200154312023362727011206651184230837720855200430692323402285,1595471651815824086181754016966977393485680878293197372,180784175838539060289296848475253908030,114009616956768081940358183704952290823501397631555,680953651138660697826073430324680871320402450872641466845776974049732125512611767249389217559449527918151033258844740,121319355060043456867103959883122723962839407632974,315253780724700754789121777674311825458715353868823700664762723591063408404904997038414585192969808865828000808149734,309093609839993577113376889413651263542361552038571008685682838657479045437965977863949350766229298106472230450995943,315253780724700754789188543565969912792144550095301501914082086109549931281589154446526843761046394994457846258705128,38032207385335369270489330187905190448478790158146544562731691323189489454293457969435775697783736003265950753513,315254081778509811819858655913803632986712676334810716715974440731762916450516318842663870485262963564698255931581162,38483127529870697606093967001258760345497127839674081451048360044437691934678209850788086628642464003186210480876,63734749173554287141150311879769026132396708013943921722281506034946049443039045268603202541790246154877603521261,4697647403548669141369887041957938262852048364665617272029702004818076588973735311403493625447531974534210286,4697647403548669141368892395440654527300608181126672372106164935900826219427248406858555594194468266001408751,38483127529870697606073595149100732610093219665766527771599615299886683453448163422143320959068208369519504237296,37731153544921090956202392968844316360538312215784509707747090283579998520960490183072857772210235864715333051121,38483164279603248513166338341197490796810416733793223642751966340144994787519398918139344479579236288975138300658,4697647403548669141366405657841799829981764337419569091435730989996412040081326008735814188027887773798212339,38483127529870697606089892929306098784018302136533769803269297663676462671455956170885476391328313836214140642036,315253781128363238913364325576733904260565856112228649382306822536353349118352330362618608047238613359075562222625525,311559843047451256487213169642412039608131376376824655072236633812843012335741663574960347248392071038448419966395126,4605853704214000360864549922932392761349502186008520768935609889471556776656331848587383069542472560914047735,4697647403548669141366405657826974823062747724336403833370732572126181402204143523278601720281971157691900664,610768827601353190253101353884607642302510037638138985502035227946105227398106224516490800158536714914890574242882297,38483127579145903187666546136241241866435963070652181708326112869166059814854544704363458253626365507170547639034,38032207385335369270489330187905205273485709174759627727989756321607359684931335151921232910251481919882057065211,4642603442779947168934541427543259106872819053402236393193826742196804145754589880211698820376290646827311868,4697651889600005922017375225008195887119898197771561967185901783426734873966944125727114008211798500774617853,4642603440592696444151529503170756879755197688049066962300614305771033539344636881012322897152777469804258046,4605853704214000332345051243526350687982750986381825343125056470395572250039324394957431727817180131618824959,4605853704214000352716405653344031123951518634971900595319941319356529451835609816455031044444572260203864832,4337681937362373356937259524886761012967710757372284931262275709508911063306492510824797674609288943244372047586306138881,38483127579145903187666547131191315985969207054639900793253292347450058352384025193455795931250075378322988180226,38483127529870697606093966503449841887647023972007336013242976262809272764522341129782144694395612402347845722883,343905115531862003617792557418061338940677270556678485442780086899603654393967708018445642632945787613056132083274383519970861828,343905115531862003166615502958252774896607311450209788678028417702972226850707610600746197741755436421684061430889854281889981189,233962301564951795799511799911164977928,28559851261621994870869425868546896,10714332682006909247608453434979306600768012797415813379614687967844291903377712954275500904260544,5659280636215048992161870876176459178592467970736788532357760369365937672790492559881106130263046499382403794885375763393,281815159004974888111431009471082800067,120218501346301714336454482094834431644618510345161,1791347407939630929244617348974972887999443,978858411395743981019850963273343752913471605227807456967393450647206040011960860263701214937037895443418,405140509640985182829758132500008741882354056223026825044230144551150343358012475206777329569145699739389936042877927,192413836791193096644972514040774425931753486469239814957710735334579275970655129356690385611504132080245580352492609782181301465351572268031]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 49642174293088057289567618181795691602667465031768106919948031486678530288503721974408963839024131884586976881290774178321942964490203908895639582616852697723969563899504037273588446923925174204996552718543291037451887225439446936826197181139827071034842440272941103290298840312834211635288533289550119587985107186381247142761856341531694732911422632150545899453513631783953081126710755200236726548445938068318597042757578147561378042094046706536507763131167997073271766083195810443507173595605016936890574345183875375092196541654524147971988212607966747665185846602201921825327437180414931428654695717192668864437702791018449886468088005355220634917281493302612961857813699090968502407161117189214073812275642972055799617970151320527075580464453784444583969678953232533736312839773101167527149336935283463538923871484838632156406024262938191965407721346977403617196619960285905186252057608131195555072647457660355281465301959871895254883401710086729015909253893018665301076210846667906197299001758218469396825102349506260110255001690643157956340279952807069925736346864618553819797918161865671434949365047664371468993133991721165991590230509583191438444990462465302424911209463420054272733606167211592483042754051393283334704719882975352562465916353289488976063387862085439698026030189126305559799033540078179909729381237538499422034321839667395460756182975606097515176670117263118206568058404930342879847963887132706575570386886242667863473198560517084928198982744194806596911108022950488875286798279717860020515051421325624434719510031110958522586007821105255957426714685133356159208627076637690369309362936137261013330980067485161267991237725754588264261425484783802737853675899462208788175822687151397595861545235635656960808841594181678891802145188832261800611862534794643480174459067405604572347802333249154036593440246900649514041467624347395142132405797887734094179519129313294564664667508712619526184129049229488848190605152229277664997306233648874408717194929186249246310957504492513226817076089640759612443260891955946846105654237902835254168812864657446048639187684929882377749013030669967540687472896036955538309696668993872198395949081526291936718881561516027066864716327221122367349496426158000316779949605840956789550336966304325656856027416170243588560205972827492589797802530258904370328947069056976111943991867848218022456887058644007844449293154228325406962700892961882075353857550042455583683409596216590115405181847209593525848966544441839719625890543367493955569151604357568722223512217688729955865726393123712685125252184951549363401069888793527584029663639476877287263043537717981949964472553873494813471690426673004393223522475434986162412523694372113348919743408578071589399899954014794451105323027146154571440587079858739229184975817075874714485068143788536125791619008796505027038647454131664163062482564550033711503412421069948648315650169158720098927400033176050343883408157657896969796528168809002019629048097698703279799581501501880784932321324871800517119633283414)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1644360053834293265307051744656921612199017,186104252313359596696378314380592456846,610768827454549121127057180977692040691623529413366949019956476414960150058883707923465129546483454727104104690197827,5084113544400336096079802746997343438309960957448432017698113802921425285331305915418439335780477286354986850019920946500,309096916899942095062427978964477538269049078552872003768726459239489913248037612465041337874959864640757494571967850,343615741572931109709129789014800573845,4605902979419581925293551221433456235081853547605186551376262951143411467752977750278721371391134574617666997,736945473765008528149695457190783108940086683826507007840103095961546803690562975267206699791825869317586,736945473798481104806675402279049809995629558931602540727000044449374776036958792736330903111724127331799,4605853704213666543623999981475633377531241558705945915101610440962340413898445141499969553608409412035257852,74558172804893645403266047964465610355000606736040010024657367009971911475189027605879041502413164528733387859455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 677399945361048069582325505991332761063934153568115959072249371479589594159971715718871753542144291074355264520459901140691083145382937107387484759429624682854471042307793821533286664668649358096199528545451064374735271842687109931152631904217050044322751039231805919580370433599861361168216664326080182847173794453072673622204475656707191450653347815724588484055564191860559478225866908415920657090843284104774712106784847870346878336972420686607741910599034804830787098729736325931282085769830597094278285157671675587246589236402804460580377329709097788999900000110091226879177549402768819593610743532454994834979729130300602023012622034515665720701409364549536006120401669299953120024971356651371541417969522416609796055808597255741221576686199590351174554168067200433525586526449558605035507596120541863914180048111748297768556214993417369185357282189246090439044117408495890880745071424904297348952010752592719551076344833655754353725522623036624064894191667277081731905781056983013364119706428235280557557636331039892176464195460891804085577000653740576536090544928326655092970284732118974736350208502691215294752512675122023692120834619412385056242474123819453700426159809919205005722288641348999139646073516772569598023867059715711619240556634563009804899247374606117314358522933324328004991752668161001231855940044070332188065496658456786363905984773251533218067034766856828188638926127767463772350665330463421732436402386793180136446163706296138429330027260314238392671583714982424487262113322945693795750519901525939595304663627433319053203646298139925620045257212392195082349110776568319053207701540752056521518867674240884671896017900805191473631674478366771461989608720211703656550394023470815491872258601842467923047051071561081415267806642482428344092112022555330405923757997306637746891759849168752059973491631118097224922054184803036415433074114548774358388717682917232868115024981683311838202775046508120271594851623280622065894316004821444258902702578746524587661760405212156858549485366185208880978867536573022891958721952741725926657260357613497455533143669955964202218334524146346264149175137750128219872719999760160288518834557808240243962236764554585163605355436506643805293993534121026453483177449753432339290391355856879623989465041987551115088324857061518333322900711866279278043470455558920232604711626719216442587194459343769883715493455559637694284776581176611859124062336495659438556156941218246731023382051189296639365434240164261661722194904496196765178534491192684295426736507719697119018806900399626923527694760620516660379076777386926599940437226914620362508898201042948363548616715850375219210797327100460470490244857741245112984539122743771214839034521718494883312782261007287137360323722017074240178373272321608170459001853413678432398449940587607092970935702122627358954742084536529)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [89959164277955142596324255255298511706879886151983935140520892567393972497702285947445449617542587999,367550364733101961323340660517142537824,233962301564917944548451068987665458789,360820050377071305521224348855500178716772951278111166420465860599696472886041331079011198081759874595623678682653540960769779302,312791155337426097103790248602738182966449166390168438238282938122561547132118998780654183231931800051808709141177961,402582038136814802204468890,117573104500983929930382837753682873251857412629586244018576093773921693231612962145346649341254805292,281811183622982011441178789212788631365,38182514079275646952903737653700713964254521839412728428622410095946271694921977415638417029136648114622800439158,38182514079275646619115020581388938350396626756612354768518198036816336513848560466452457407955015297176252295096,4660951425692827956434939035814079388476150727125532004834573617910599014616111914161921949157794484358064057,38182514079275646919528940217436493926832307680513476637955151934123572164499452293535076057585536026904333756410,3138931044100616409213305657846741673704251005068176435199]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 144989862333576616584822282204271272744322156778037945109474607829517547371826006192612036819625719284535388058241110801092591363800051131201545174801223419306238363035744850989054156891821346400663461697364534150573267923046445496658397797985774124161654140484754572339565571786095702903282109736619364990573819752564148698101023679608198221272723162356748903725839487630194976776558480216184022140794366263631985875588805958993570889275007168307343666221877820041647156866142852039760724998705917856668955698915078552891791473295998117314208996991882254455363831247436218597751219965594955249988837534110569223496335588073178751730416503616485685637059540565897586006079498262648013697735007062925137878917915334186107062253631254996366729403181867359725979557203553275115595296937576398813057458355743421075217562870576309028968518536086168127670753488667291532408447004371465326992569024382932834507420772441543769760114447637771139061147450260965772052087062923508566896888006489700352038497231931488442738860553657629893165489475924124846463607774487451241413336474580202947331023974884538784594729530742401539806731805076318832386849646701784054867176621547493368240038506543014107796863080659952765507347896701358047740594203952485631453744275950045548740681788797233236143761052728569845523298558990332010681851889839718876603306769289679788222501278882919389499911281246623325346933566507205979119260119869731926402542469283607815537181146060029818345860215461849859090083872085706129026932612945367379180730477526214888955869218962035708884719140581178617143286476235545757829405359015890652128176123155125193069768729336724115519765952414232686056395807143718635590343247715164788716132725476207517631220761592367447733981444438704237008010092080462516287937198213302393402331453117608995225864934911833708091695415278698974835001674263048711618074489694399938895796470654370157289417962180728012274393126722247566815256246017197339133102275112463263973293172375694942687681745295240953784159400883728519748776979419599898203203551237246398776465448179819007372094200369553443005809527942369586110494287491751536773213744011162978446792363391853893493246185443319468083144484347083356710537704227788900635758305403490310745329619289147964742336805509865478405377739298848101783905420198671155036719587445326358873778624862541650088023314253807133996756855901654187129536897451007171568057750541606944996172089921411324523294716434301731901183004509123584144865741832982160067313769204819099045953975535677287639712212867727682067911337993807102999431053721255565384954710763362463721262986657910607509544296219642893515741767319543012353565464239508405397961863114424377744771949411075035659151847208381564306704548309937921642030507440963128189045171133031633759701299978983433912368695662717153209750286830415924715074)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797081644037650749394020273362851092618057315918558907912342602418776380840433500146677367930202263,45191338093197813866350240122251416,562238001002669291156653572412077611636960060148833675341400685850067217000121360327080987767708644911257,4605894020440613295558148530740651384950863772087225652713693286205125450186192104009554439008102354406975642,523368022091830167774020696194158103686244464102321718825042322861197268019389461937872223939026382173284497550223516,309093609839971175017413081892850799646605650582077831991616236473870591871711448347649095570496754085078981186529438,4605853704213666543623999981475633377531241558705945915101610440962340411903872961263777845861658458897623204,265862475864986437616181156932298909973,29856974723799454148540271345183000,37484250245332836636074627270289689,20742951291692311385389644789357727708277070582358400957700792893084797871723150211056483897866392587786242339789626488760602,656327848222774820026141876688598456379209803850446708416777894838111471808687747699327966037257423188159016137238811,309093609839971175017413081892850799646605650582077795790113775014633876451571728468234030958252102895398130729199900,37731153544918356325367807848248388628736041330820043431410372926591049371529751685734204217029152974214046787869,5070913132336810586925625682206,4605894020987526145975921602361682469651279356097983357016731873735104755641070903700503375725064337636829472,4605894020987526145961001783852583106278550956187209555343786524060756883359136906155432982133170511045306657,4605894024815214914331272651504462003734388345555256059406908287805855444576554654754340847774318570835650850,312791155337426097103790248602738182966449166390168410263701078317601255687702498942547184252325302991886728453794083,312791155337426097103790248602738182966449166390168410263701078317599428721447407343206821579650554701098316646689060,312791155337426097103790248602738182966449166390168410263701078317599428721447407343044562302821341337706738636400933,5124467355609745876051262301800085181807265447627963434029256374357833323075772073502414132868566503208661045662613350694,37731410423493791767432107558873507526560368419055339431820595252484306056288181719452194727196046622524394547495,68632568481786073402679192468110028102911349231412539923992080745378967801323930551940816852358375720,562242375604385859911396319112920506215270577985697552587384830652050728681022521845228968114848721381673,68633102490769756104388756674358021532637002978052441729934171748184968372266129308143405496858159403,562240735433352876845040989001078702721482274437032957285281857171718526239066598789462684315740193007916,562240735233104092227455668776545417768086763693029408314345659989183375505733499497527632751087497357613,312791155337426097103790248602738182966449166390168410263701078317599428721447407343207049366664330806569902618552622,312791155337426097103790248602738182966449166390168402035776336497200612068248951105540382930242180311492555897415983,312791155337426097103790248602738182966449166390168410263701078317598697926005471429199280438298081320313964072118576,41649108592760665377370515037147151214247310337916785638881267856271944147718807916200277675002591862796479033821357714549041,315253780724700754789088402876875561238677931102484642228382086463839506656951294844489442853928241939261498509601074,625544579833261175318103186420664046363969704660108667895026810492309975752860000323080520739405365584569999529453875,4605853704213666543623999981475633377531241558710365043820050289194203225917578923666199089424755257736538421,20991059103942202060589053678007346748302553670192994131048587150078368118305204961365444997005903580004954636738655483439415,4398203419631568903492486106364278938046025496456497050147723949626075401754836697361723898357818157425349132497966967096,5366550819054694338975810819567361789524386299889620281027934128155987294047000710064774391366826021861988043941969242425,674797087560374928157553345212173836653158580874502283624579529069522976455659159011671882232468548003287156868098362,661253098997324129927676756701116408104844771259254889250271431513642187030081339559232032575956318561499428432226619,646477346673676200223072116663562552927939869032830346749790821487050041365769885579951682730374475196196942935861564,5648980704179792019649052128571436670282692161692460104823865420796154860082258265975339369645067839579215290110490814782,2562385144524194587474249716553631194861151571068259589921938472939640367417233449073495386577240586327188267099104586047,38483127529870697606077670215517719542275850559905135252936827370481763898154943500145224008163421417549538109760,2562385144524194587474249716553631194861151571068259589921938472939640367417233449073495386577240586327188267099104586049,309093609839971175017413081892850799646605650582077795790113775014633876451555392256733771527683114417318269194185026,5084113544400592979124337865384339611243105794682217885671947602528117559079152485697389055566651267768400833718415108419,5124467355609745876051262301796011109854596475455426542652437618035730386288440201001141851969857740609134372250246555972,309096916643063522361416504537849542407682209441524562087436988626051282516755227888563482697796418198769946887039301,37731153544918356325367807848248388628736041330820043431410372926591049371528421727571673569696113905052720146758,4605853704213666543623999981475633377531241558710365043820050289194203225917011006293776528369842535507536199,68633102490769756104388756674358021532637002978052441729934171748184968372266129308143405496858159432,80118145535006691897722397056713678757227759259087732961032457865980404273516136258887359532970667005176415627593,37731410423493791767432107558994953983240952513432629225889062291677235441778060640317679262970595541667299830090,2562385144524194587474249716553631194861151571068259819079839236962364712256205301788715023032518110711972424413784156491,610768827454562560962642140369797873441787859260287759094143934041901388168147407612773880901613251959316394188843340,37731153544918356325367807848248388628735930848955310438973851969078912826718136419706395174031858251892548282701,4605853704213666543623999981475633377531241562001775892973527121073027081555040705728642944713577526622005582,37731153544918356325367807848248388628735930848955310438973851969078912826714148005552294694953011568610660952399,562238001002644841750976560238724777530669135584761357888189732567651760976118395977159496455438007904592,6752622163475773175024007692329582678482617997247004193481920502053894729097055937927622862483788671070873937,4697647403548669141366405172130100849602272390462912265624836304697090310380259502923412875270526145294084434,74556741650555809357068036362259985696377918724142926821249158687709868673672249271650942994553185941035090553171,79516918633816590591382690023935608478219584526567203074131391377268158763086796497360652589384166217200240273748,4605885061461644502859866761895211687527628574441208674179983751230603757418008308991158324371188401760741717,68632835492390265990628457296644750338622677639987147148337928367983990594800406728074652626597292374,373681720569867513944862514950624619747489234306596921610947501965601462952251497394688324537104630967292716468914628691625093463,3061200654908354674236313722475516884971431807439459864041644135371506763603477812610623619852371455429516165126751585906819267144024,4605853704213666543623999981475633377531241558710365043820050289194203225916524208650202450023889539805849945,68632568481768169159054755888516208194661759714870839045965827121769493985758671977537454006020974938,5124467355609745876051262301649337058859960750915667028989496980415867116568455166061982817752035778249281738601710856539,4605853704213666543623999981475633377531241558705945915101610440962340409910112097224818643187643657482250588,4605853704213666543623999981475633377531241562001775892973527121073027081554310509266304732039494964711893341,4605853704213666543623999981475633377531255045266118582935836538890508956484997374911304587046461555255388510,37731153544918356325367807848248388628735930875918552534367852615678469714912906112576429428435695136310881790303,5295942423950755432227406779707904433585683407116946200598972192667047045133656803469552796664993982402380560121509030240,31072162627993493194605762125507105105685725085396473252916223415922331737704493313068086913700176414864796321309022060915042,3793112968239460875246822678688333118421999889085828003338689804505749257080326578726969976992975209731891102627018156387,171958756179494519280345527730236184562094519666206164822558589001711604290517624290156360498968531618782278610234031389341231460,171958756179494519280345527730236184562094519666206164822558642921604938591809186245599549294935884628668608568763024441694333285,4605853704213666543623999981475633377531241558705945915101610440962340411904359758907351924207611454599309670,610769579171675657102707319352048715290382293065438325300512245984030471704455033794334610090234594924766701411215719,23261656381827403636820032935901624182780158376902096564610663991157610009125319676184591384266096724453836754345903324082726295855802728,20991059103942202060589053678007346748302553670191182560640519970321533889881976771649223960692925940287562673393715076245865,20991059103942202060589053678007346748302553670192994131008142289345267415264681164818870163522331838744524357948437621221738,257251089634765477026229873715389874364777132788731301042173587802680953096277866261758002569260461218263674746521899667443263851,57121161466763837768815792113898152139154130831012341032033734378422385519864854954052638915049831816823887210860,6993491186098075663788186781165224825610917533192078365964441170740372775524789725788303470622977469108816871429160588765044485065987288942803790189,4605853704213666543623999981475633377531241558705945915101610440962340414562328952833609591669272579458312558,4660951425692827956434939035814079388476150727125531587953881595845025462502791511702229358195813992601069935,655096535529137492550758156685468968447801061998244666504234562109918574512159765522406889863886721595405807053285744,37731153544918356325367807848248388628736041330820043431410372926591049371527757194703419526366343697311585118577,38182514079275646619115020581388938350396626756612354768518198035720210285850383277799693783417803032435108194674,4660951425692827956434939035814079388476150727125531587953881596157241342458790351184220393859311449552300403,3712293293359771068805401222836222420148598681937523333765630155206957193110071374030991811211872630950096461330670266740,30411923732453234848791411293473907840869319720006177876532448321742811359448752533758004375671108102299894643504847222057333,343905115511675860762775933552013144114993372472346299275039502974389829992624666792743507402522645839302067397199133056639805814,620619329150420452809261254124571607955659913808491640586454437043825634980940981918197942217068090496090088998545783,4605853704213666543623999981475633377531255045266118582935836538890508956484835145351082126221890438108916088,37731153544918356325367807848248388628736041330820043431410372926591049371525763271580103737802732338342483044729,2562385144524194587474249716553631194861151571068259549477077739838937326893436902498661821856045407885866567699892644218,562238001002644841750976560238724777530669135584565198458958898793781892556722390610127825831845012023675,37731153544918356325367807848248388628736041330820043431410372926591049371525763352709742152114266128952135362940,5124467355609745876051262301800087668423447496561174210940497108462033825356526060241001335188450969006146108329491016061,312791155337426097103790248602738182966449166390168410263701078317599428721447407343044562302821341337706738367965566,6110449276794632150968877614478779883644900223762358229489640311324234466802874533994468419502047513135917439,4398203420533409255277364592751052172976238147451087711190280588453232644585886389380797697297382505731068870403326847361,2308641085631177171886985717294269946145154,171958756179494519280345527730236184562094519666206178392938113689419953809989772441190630164769316410269844109128597201825671557,898206274348655244281944881780694043296009104418826349561844118782792468655791226180130310471895646546311,285799435537612702230394084892914166152,7358105801924941113893767725177106894252328923692776928656126190447043704755315020889364589920997254111537584,5568285394437245555802582625696650969158427765351979508147469906826870292688397947746918625579558349267864870662996863424,7358105804112659098083493944997073858739487411066781027796259869446258749783761162785764800948433360890472934,309095714189261142159004077985954969066048968047119812617169914727689800114970049912418813533889475144197848795556331,493794572662678950523468795511373254841305280210425465102470953265839535575044532742871339968827462547796652118354426,3044662790581842364038826249438027870918281639108610779763518557724859389094596378195331376396512716976613359475059650728730491464191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19771531739462968754445897044611935552695433789972069671574797289064147393520475008376524435247747189471422655492955392057579985635123572318632767836087567573285805616518284515833962866578005214771272292390091584992511540060875838064984765813726232231500648821006885866621986676412817721934387146141134436650810407839023824993937304639882436083070362104421974742948663345996944720897502519052448548479389187456086597892366573082049165634437345566382628650937900230350701322586531606041292536217255373060272884448840377147419790636685927921530309783786605139531435986634302756973815412812545681448191160934360174874482052855472170723305263937792316480539332686360378927522949830362425863269579707032778425660479808502197181614723250955545484435120814619867777821035944899642087316076078533150986514847563182785476556677050521665025381929291641587978137293104288081782765125625278858757379727695834154150931599568362918758134634081530454168580020251791979976903941249599700183455337451447389988356432248380262969527593535013922098283762571892410991052505557145107535308817541814387235099205784297784751317527421683804956236050515279289989631367341390074438199421416212688450849514067650128301879317172899101275438864789263129409925457771068824312501785661055152765379527069210389131756437059776005285015334778973374315550082493785154998397304012589188292088706445256412592017631463226449455130705595768502074728397678519839209783020462133644811021716896438249011182436316865811550749969658545002439328450968505348174147947016891767341106249931235584396901281242318970942351256292594220709870462785648477821032519792226118017006727633985483140763018806101986695186057354284467063867121193718781380836650801201475944826662172648415253201717300635957210441607270340204570110126145474668831004457816310276177153297056761416010718055081353873775565337180612356072384162132587616319961847629104229462435368979102423887105617400259466860543720264791424816980088721143498084339525694933316821088195184620940965236408847922823307125968928079494883604999164517185727050605458303313303099046845018128123605598164941994180873563171013247651509646596318128814104036479993679516656227341777124798068413598758057049820438713892606534832900916480269931277304481680081272388290248853485731073832985495794854314731931286141975175045540826640640692123789240144713500314282800614772666102079694556979774183607993665853299983236330091742320262923121835875842164099228559234348716251414882156237804444343104545133344672780236466592240162694964485081822531832517854064192777314853311954275904751387031914187834210377597187634051977083988349863473609728660308649275206553112563133220278004204902987696248346107384884759078501160512701672715669849315950761099160699202183088883193536916043149225290599165157141771655528237605874970955232537697474376634826539623157347964896066740584402784629629824431862663401720601525311397109771817619256853140510124642179428542441166642079679839106846787178449759316828879689167328175857264451156018627046525079931361296561186514730840557591421352928372744225214806269403960844416507649532292549700038244402461313531867993195404172596931252176946909850305812670120709522644465043727533157325366911039724418347697093244546535504228577437430188880359713030638082269577086410950320030643485097373883663234152558088)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [99757478178645828038646971660450570450421823384119,38483127529870697606077670215517719537752390695864974219769467816992628007006217382608439248081878334340765690569,40242836246231324289216501672094410,568963797081644037650749394020273362851092618057315867670151561992800959777925197901433873145652286958284,44997404164303305083321460570770432514618328326669479685761741,134473851578719253198229512413651670271303238036176,109644420801002249915676775299357103995058411030022847068352828025083549490496669256457068210750073554,23594858167529844208449983543747379276386773716,330047522103732358644607761,184820674510374806180937404561005669938610954465482214819197785570123980637383294347443754380177107468618296319352343760700812063,83124224954434443346064735888340869204325787218103437180844128364898489702386019709576105895346364986500003212072,611518947183022322625180275133200701915373680276948889953836643577719339527710496101126223998318956096324,5009569941119397825400657424211560278960328998759355464791684762071649967345450778607798034761139813213121443,5009569941119397825400657424211560278960328998759355464791692800419961714610106071249936362128531294422936509,1547524900670038001973731549825410442418027230427982785,74707452036086777663241867034549990275342009631635707334684844991787715709395968664199564811207536718285594241992,5009569941119397825400657424211560278960328998759355464791684762071688079635484638232228581556702841273428974,16719242843024056231298941538041493055104060601582357580641283755627662479594161591714052026714005834852235415278762502597226146281139199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 34314443640487814108158520752097920263982784425037797423814933266887705326658962402631731591999832777499918225633230857235368236079135450237992300339208241525036177889900209678697740264677995611716797447265377912917858163916430069967781736529254054045593528337025109305400587510911859677475929554080091778612219363046201648042136679847671924145993145997508848432403099163352843581872247590887771427614590971891973650074629495296211287416884038072316624760397693505759744642171726545869345008979874152208814773299347303327667373789992705220787296014590561915401671748088234225078230630328458473132326780596456028646088883758187639466907536276798658334339678155120139526764811619935231276246530482657171847125347493681954772712753528971581210160773645802883662217993226151953252141566484072051031095855409377074789771676046720983714030227033331989235243254334942420037098758323819815749438393918382886717479753451778782624854604984244162742420470972525411920527798698037749717437954238908259551017417917588304998179675279495624339164935090498475356138687258484522790458540304443988316712855752179559390126272820772813023904087243548595978717215166814781076666053108879151766820649796585436778669424526659257118784669970732511469592100543506754625584017515230358590729634980406306011768584208220817415754037465398928575492986863402385177553812313533885000221433433029501411468822648513484194659306501695843672124787635413399294245397074727093273852125763848378296096687716006622522510242688160559772616929068641778115455668110425943957339367802559899695963915173113020567517358573849970622548407111650045467478342465638831872566828324886754160080491219610469076205796796459169687328282753062390437852536959738323454407434263266647991533676554544382802873059856278649071254107499260061282973449169348149099973111456818447908444465978369498749829915904532012341361498720527773568254611132051915036963942244925104155625584022301042120925566034423658547792097655385819262135334236211039811088152646788593760647333598226213486408987971380572224264235506582911189045783902120801541415859515323955746282001042602261015305342346963247856354036626252843412600967725160258025245647068116572075400246450296556546879493096273936920080033053710895199835528571375676278554929039801496973074173161698989421408402313209660930138160942405276733353121600014686051740930144536969204375881050161679659915849511474684943192832140436116819931984657806251044982032995896264446342418893586442204961855460949174094018227158966529201078048150026748266114055563019063889577645987706088131452888885933181913967599795507961481685726104256027012434198709853278531767419115132767390135852830245593222373104336512195526442044885551641559831633858570328198610424768798257142754996257001967641585861134388068809427746410798960167674120692186294727429485467321244097600179672175975132584208848542240153)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3712393033746732769627857823910389140731118129883566635318902383025245527276458973307091264430573016795346280996644432921,8018633400869324356501608889394446642624209225657672061677485848486681363931386574414934926494297146566192255,233962301555014425119827921705714101463,562238001002644841750976560238724777530669135584221913464552055781535694569075764010773459825749487889632,568963797081644049089790945129626608651031641738161470096666810975926294926108324732359626294637975678341,37731153544920543909856868473333124227055669757733577896042717280174910392562529455560080723858525987047404055942,2562385144524194643470602568101639028106078862995294744090775349406948945633716903972815644784108749689340051912701095303,312791155337426103939282527827263910557867544083814740415811442531190295484656307781479907068838138896580854893620616,2562385144524194643470602568101639028106078862995294771057304034786873564469351867722675720441184115692446852469705780618,2562385144524194587475070069131655555920167967474775535678627543752300267344140418808916159151835137093158816836736888203,312791155337426103939282540051469607886049146749384627788335481895589526839454867074749626090423498169301319941205388,2384667895700191233506266430886757632998337632491200391091703347595180077548657024308821666875741191615217369851725654472517132332429,38182514079275647453525699197664051581770940439903981009214222518603944398305654329412474605906992228884122021262,312791155337426103939282540051469607886049146749384627788335481895589526839454867074749626090423498169301318330592655,2562385144524194643477164553907720251473395841062275425960326153592116683594334786626549923342386722792678977377449127312,2384667895700191233506266889620079736408990304175809682063222890698182760484835961798187790454204813484930249924620679679539471822225,2562385144524194643477164887688287189736977638154207053410310104503705984858250969419049672656908880738415181636346949010,2562385146628543877445218762657840894817242612955780652961089836223151575214913605804794630083017317632025333515293928851,312791155337426103940083563708443617886808670853533526986511523210456117950799239062679171593772092497455828892233108,40988032450142041770642862839332674083261607022698188761890938794299682927463617480178071583047565265325678608579001380351381,2562385144524194609874431435434575869562319445822468498827340004273140819303169835374430170601481578103727857204216311190,312791155337426097103790248602738182966449166390168425073242094178521158234332355605980188263515887494539503367990679,312791155337426103939282540051469607923105329955480308857745811615220903993930772111130053218002021238063194085371288,35121160727126481013963974349512441438741095124884477072124386664213974764280970551947183634981971678614547277252674952736153,291111202676169155090436340563598434503268499325483481109946222131466029322229408118440853782165812005789386135826040560724061600,529502189619430341423005317174579103972492150820275312489742334709139506942265294732800274738998746129785661067210150,312791155575956683611745629472521486459305474232997215901229113266409148469533157688884546965346350473296014401973676,575683852328206624990348822227321823350389239425259295883127358470518720646099935991239950142134772936130,568963797081644049089790945129626608651031641738161470104339783878340833851731203418736526424814886432216,20991059103942202519311176237888626921726260700525961038679313982191268101839341183802356403705709680317950532173878702222810,1952184223527710448321094130969225890331466832450386539868758942712835891292817716704676831729730323519646283557696300448164845039069,568963797515528646930298435285636965660120525797678922543714036669002164955740738020578514309681959251423,312791155337426103392803635352064443268340909273380465467880952196592761410087160497441949965916475458626841833745919]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1672659817110050124448990128995071403887936597500282534034334217604379169919402215062901459336199998216028296119683833128161511710011958324678225952752742337751524420872314127077884403390955815304589144444991993775272739099076731294529444312928748860038242283049283099229127481643949234853011240128823192458526065518192940753612908599689462070005639437797692256179552667076580103115734414842212148846799031682199384864701754028468070280904811986242253297932325439966546133385602386544844238459236622420688383644621244106086247312716921893619241216121358698336848836461776468503988511805188272430325946006879024513081125134617682358778689774397876303303401571391550477760196528300051595737559787043782115905332478475331861103466223782830808596058844554857181666506738527348554716181404113412183731581889059156744942046985547759959152989661095832131278712246154872788123664123681871414334090023946018325355119071585450651121510333662734563248129005166575357985525034736849044290897395438975129759834755734637293357303817012963951618835193136913642215286210940248862938187574674845842823285776255955436938144739320230490805985957910429747408142644023130633177334812932159327859968568656315264343232089079592637010350781254421023254471710599092344555983215680409337405561542265068732506194619002506033635932245845345071157354812020957624954968337283896199302370636942604211375736173478146857578156036728741565936528677833474736656806263897667653486944374492465449218686309611692840601764551705440880431401108950081322332741336363249727527868044438026701519787282969916224904974022816660104858971045140659579352048070281378179089116932433925060228280775720407201351671923800183710745659310922596836456805046028350239587434895428296857215039647867701126592747832224508418994480563537865134407460329353266764800639703493042742198220986753900737520737409218644585950630766063092962872187782745407637150124380408448219855194094348284298251022493773437025120876195355215263278689620239523171273072991262564469929013532059697779894185097590212894898731909298649331988613813460274755902530085616161128319811933795734708283607520097578404846692306742840720089328577217855056341154350098113110016992901129344030297671141685300773460746983494502739947608195615701964397436584483607925356141946199088575676907218855489447778134526278312958432461591715334498699843187359407276240356943015996665608163390680137234038257269108624952479822219320692244928385162655659125451111633294303783373612642483165311000955614430430956060348263044133843590499714502481904865588218500234272028392815094234306085314658221761350375774714565989448333822589694299762820223875154495262090521234730986204429129576591575068878967324439854283031525066255314002362333082593156721362222506888274093165302322583995288907376167635069485808131393469968672208419527325556378855367211331112711164265246120205816996526132819584350020137656427552772823938803173565)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69453588510942877086156121231643873126346635954365413830159522824209752798573028354434371331744181802,42723274077921624751133269429584694682661357630056242177573541009063825737655195817159252336760183002768980562817414408023596,2562385144524194643470602568101639027802514610171179848051484390194537626667117904787266200419394867573232612417363619373,38182514079275646619115020581388938350396626756612354768518198036816247305420589773844390774102078283335166176815,135891329263984256174790097505522878772834633921845323941684467406444692327877701170506605032951590448,20991059103942202060595774006326550835088483031493718174805426240912805103398551205598930572044178251291996992067405265088116,9119512739005215841159346063290013784430366354410997720061500323825252923279574947262565876024608416713944788,670513571998710102039916191917481210613860794812706595,135891329263984256174790097505522878777771951111870928870995589402630019292937063744703887929290338093,312791155337426103939282535977397655217076974212493259197905513572363520913427164979370275321753674432326923483983675,1113222590450879635522738602186904046627196470892473521536269773258110349655064421472155535131797239213975,5709606070470958778609252674142918364102766490,9119519460973605974202274629115117949969993489551344029240440317877547930836487689240054232873383699069120435,80122604103041972675740164392306979795789253101850158773596350061224591812640359711202174496195963220122243542983,670513572756935440783799372440921282776309748688072649,74707103424295780140665033761711046246154186666404610287537687084052872649412507799341164911192462863164130832380,77752218139698889947007936130886419479050106524148417241824264635022776901082618771006592286098149060928905612370297770361316370851755855555069246287871]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19284925012767095965314878648872126407090769871565641109301500604015370829734352754434750737244767706479665624379848766822103609233270480642645388611345752739864449882131675487162103706066168306104910253886028813218528121892359148240256565776594702376205870378280947387930307051323174592291584060090714779256851137933541962807384060222597165565274470978428133444540834802334729375604959377807629580995763412126008857643475261726190214806639575609017116551110688967650658557283415552279491210645158329437610545314549692098378492515256087413816953900173394210344263269140738590377041959949935059175138591905398987700407120526793931829064416767507263330543802281330401743767322652544902388042746084758904668251531392405587556397611392483155709085131092501209771829161527251753164061182111273556383879167067877147198873485249317530634279042559604557418989063113886762401748153119401216777246783424344649088776235846467573615507283583415121886186158792604919858999636557955542422327833061939981502801587899743076403383305265805954245157272013133616865058812644901373927022205579936014485531672282557352461730845656281051486178717867916902155433434092530135262822560954549080816682586039066407995612683160618890869875380976597696032619530001523483232786782300207363698106824272572158935369173092215561663435375972513816647994411866700937186344091937362996427670677613466058379657627081291453444179123150214321723768520073187721524708376036574509529400708295308922810163426129370449482503067276043346084285359395977365831357542935210990308542200453807586383739687270389008824644044250106319645849660175526366197637681364262724078302769151024526141219078387846984301406728778890416215185278305791599230148326917005951217914327959347244725784408523176808248784705940408996996791552442454424919136307868146745823840330136492209670652076630525727120514050776222930842230314060327394181565963824586867594156249327299056216684189823104357085434396912424715030914317825057082631678678387343933800355496315602541669677823519832608160504819534137109806529118766244514348350094962711386785730423790591775375040144503865587997585715301745555665153161328138345124162570096747454705081778901477311729084390340973126073322360489404684765511275842063134702432945248595149884866230092805964128204295161034478637548773833318637493779721003316919134842145991968364147678852900718859481878114033835789012147821289185704552474501233311925097391188792258545816776982752823728941516631761931244415026792282528191953607634139681528897763290982115416850374640652577764311607855249821859898031143163619052584225489701917272483254455011173649977764838023922545549224193334538338809224929591094047954997760742189086914921879648835495737665987080624537988471247370762394928558996408702852303480658732905848018662850094366811774489492193306150385517214874436459586189445825450043864911184470495222922)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2532098546349159104661821873700894495639290842573046991906835069956640364834134003744187256502779825637151775731734393002,4660951425692827956434939035814079388476150727125531587953881596246444323252912843750363266949904895307788461,5836422547735818620889772407308579815945566790591385186486,4991675295168767875983320199357,128983095350493317943826121997978807315475684503744,6269215033250214847210849102482633222666434118071203590272010822417321340675769942448172544828303417461148435919653440794013503528320245574155186370,15577653234929713199536579652268230,75909502140153227669988251495004025852608414603148666949055428093338247585542001449135169189355815531453335810251,40893547058152107946125137409683660,148890736912883922619241728600452378830,568963797815958862357076241714089308638028196265244436801495784896832683790418384794831089782462194233551,37731153544920543909856868473333124227055669744247022142503601493925214086831961631430926938574956981343995670865,951960969014134770864398951454472877622640087312240608547702979886463547739044972651577367137565959893377,1731605421616690588823520801387195087716132428677305729785202174388193106089971792892605837699,2582562669242502914488349469547023374857430486524177065148533213120096968699417415866751757773529948141569485150097617284,2582562669242502918968932579265023301934501298774624432074500792304842644717608503097540476633451526864936228281823375749,2562385146628745732207199422290194214478772486185126201457853810744980587203235703947837305911406436461108553040770740614,35534340885145104696559776265633002391157050020748808666074395589426184095472091595085099594150258887211833572384273462309256,35534320707622490829289561548062341527159644408783050182369659239548725058164402335992041121330792335919160199649056729969033,38483182627596004289519327020791390907454369619461497224934677633189339640407715815424721538828909626894877569418,315254232085266467959961348747455222717144744449581215025956594918943202295470739538846849825125934368323003396239755,2562385146628635624113741300869613900516678912753166242713487286523870812314039016340535785217604775023463027553165488524,312791155594315872084196936146284008621735828643580631774841185442415091830063551402363842285153680666830568146710925,312791155594315872084196940220355961290708001180472008593597507545351879161936052674644740993916280193503980513505678,315254232085266469053586711138961184918220865479588669970296538299609917427009960289808755037852608143968601530020239,568963797081644037650870840481477406809510071295081426144006083272213253675467218581017168329396292006288,562238001002644841750976560238724777530669135584221913464552055781535695137003046000196393281673026974097,315254232085266469053753597356812859051701560788887031411123338221493173586443766947351445785926016092678890224464274,5986814250385127141892943294372636023582670030134148739893982448373786884286196667966258189118256230391532913070783445247458018571320180972911287964153537474983,291121134793357533458217373533487182248,2351393827863077022698794813860034846940381116159079791248094928502209086004364954670307710778623491565870412561668637868558830350761,1392046051508306513858137925291606412554378198576851160976035998023018781093682278127312405877778007029575323864649292470298819539371,38182514110634261729027939343786966769817295682290208314755923571042012330186603366224109542376283694512216322476,28796494817460958272552020996283670457526813553051193246062003879006380802046535139294736625269441612412455825432436278508249768646714682045624154163047154453688755,625545331495330304674406649112318821937803958586536225914445634197162027865050397704921302235805017383961354160943541,63734657411214934280168477619307701266564141524538341994173491659582131283980095437139267293466745768244930523577,1916619174338955504212083240013606257340858,3550902675979339281951906274586034178002992069885917854888316654279601733506561232170357010498064357935379334042067513838,38182514110635628760730923752825210277196660541422373023677122924831092438075404506540557329372889789317895008751,312758637222162310212407774081444430570892475498899487423110148692935898671496655759384619095521170261019861248146345431918555637,556485820684500152263231197031803661854199457375177433388794090918733356036013786046463079718473529483439818395664593657259952143480372260836404695671091707,1841224635652400561279347363798737815266356312569208426921119770684675625319086065665627925171182198475113140762018698606937825718781,76932971424142363473742000806677339259099890416372563532761994355794857115897961778153269765477469114676275725306908094950705988871413395934589699076607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3001194166178343911741682151386700062831425922951195676191764626492512979677696786427515601148619754829360396906796416378484107863758902404259703482271531592280437469363785979649370506936790440651956058172834577361970292748068437261863033337317877822439112180145069440668145337625996774410267434048353006873896087524570464111627140174434885929890721644514298594495089738009076952303617256769526096514798268832336702016597349689501129334960582788238003335583492387095553932773425746381144383760046794906381024644698242238181327349242794824682830074557839957987337978320977630706566352927119922093342823387555438805967134536929005977686078181658742314862208712735501545305486160456348310672889945081135991186276985543661025778975669481983242148979368818849008338051419375782296501192360804386856416127234071269405271920474218189389959842612926623453758210169011812199780134877939059924619352363400281384999737960599617384747909832837510814558113058376834039220240929735534008128482250971707849696660451147350208187986360015145894559802781010026143493969473998363881391919759569192930373732853564646583311333087151480436871620158204624631341214086515310283642905545475185212657105523731669349956833087154293164800284869716948108758580138853452801187769444683504169450650243248461122524862580438084504451432236129249950470006733500137368778866594479057760449356109819089187720825891856658230699283313259513168095683337980568423774659820974046419221695873061737337569616251922160817238274578763728865800123126124184591740966231512664182987708541003579170038864891879847442384533020087888282551258070263834588625585656876807842070744930837291023885075359868370877947098745672253615956283815765832916265979458151940820634991712434316837358518873739989124970953111728231279145021850228560487287326167135151096065358346695232034581328727744343976972307647657051865260141615599511888911775209062929278389106188410840598124919486507553400091200838250855324811935331137772892724924291329328328481747235070306523680916457364636743228331369003371353472178776223090218430105911586672782078155418284386773983680278691941925373450326646613037003318042764755449119806798427516218054297469674312789332172277795869681528115364085630298810188229239219085371493419215377192514767099842634861035332722260241341681513182359717872021608678387406503106617208427618203548099380160389779621365882281875750602219315140330077781255504072448992345762410278573556999994553353014069549363198905229329509537680071870692960300969161205731919542978842941858381554849656683641460698688961004420598858146900570477330358704639893050252757322445489682716176924765094062024378622505206060094547268725439634568248352744820404860296342058999826913234427169643001319995546967185370430487034074659264878978625465111684448033324877902178143306280882262990404941882835179117379234931242782514516170787324373698073448811043183841728665384255755742217406103670718908863420900462233685276296824888106020391772339151154540314928)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4605902979419581925293551342879912915665947924894980619843302144072796957631898615763257145940053717522952828,1287211732179710479923003828034530023187665664093729468,291096907239968773087013837868351451025966028889827199037054258249686143589226727951406159443846251770163125665322424421226492668,312758637222162310212407740478711278722950657505691207224044919100266936858717507481197873503500939109938951602264144663017534206,433459799313884189691394808909428000244505867905995831895546466580878769724321418277474249416568911483585119595377407,568963797081644037651174382495887676976841234807517442888677616995767655715190753012192493181042841203458,49820915785591122293822754077021323513595974727547075669930766,312791155594304672539699596733204202633077135242079896449941708499188697576979314090980255021289899354822511230563088,14117646546336618962276617950442287,113764010144468906045734409110642045408370069228283541138799661330828470122946918580759737292418146523870846281384443515407893170985880285616425511531321,312791155722771952282320483992403818895785270912432120717379356143180275355735897877389017922511897325510304513241968,233962301555014424234168026778808660877,2562385147680947833096769071077055012386061578282078507430974967053846735296094333299313775029309534820930004881697256418,2562385147680947833096769071077055012082497325456748850116401440311232273367253938433559163498084187346078717500786324461,171958756320721166604204185493702925046043713112735210509541347192522593817282561265848198539585120992489192631254433059582358519,1329313005261435310260687840390804594291622883662247568021754247505016794557465219561704734356713518715320123610637602671412025461891141109658623]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17030167746552695664257729979294101461238870075151248672795911306764991291766560252464506394916518271652960810563300704774591059094393801606354612650016834712698578758644664110730591715597763288688400361856761094674401053716795294732047258520451440881973772195525476896614880994927086848914891859027932868856124525789913274361640014675790258911692240226027190170277185686078999615625491295595285932744990820407869163530898493603833656919971246901725672452020147086666894119076323774314251871497974333957535438813635093743447284301850992979910629764088849607867277010160625107645815721925064686261248344787223101911884685584801940020324918970321423716450518462555520524453466264600639895171779342022847314573327462942207727450350516212441130685779648254760117096631738527303263559000962569636473413305790189662853129645499352380356806814448364204365867447139857204128673013111070558532532136105415218996575154970407160435140288486780407013512909258205331227341473058854150407436242900200705250002533399831438398435418094145301249489080414271556702985731897249743836913074066347534196419001581970834408552361437108264994830016993525451169331876906039922607428056199644310122869531471616166655804066037978751596233090686994557560437779011093066382789771028587444009054561750755690829406386951912950569293036746903278937841963270998878075894523665057462755747642341963305291842379505171838811291772514757746221899466983637732103509928823384710153537551877987250153647361575345276985206293735154810510217493858879112092877664708540862006125393917379904109580395594403161367948456924894401286400793652260184950064726467370236600194908211323157579207555862871878066467499153196667310275417194465081412384803308069259312642182315338871794082034474575674010482424049871502342263573388697700458803930923623553593873768190699938651309852967836922672685864108812374116068757740904960646028696265393486856107593104066436745772886815184906208740766516354671735973629012948907425861253200492560239800119948326788101813824475712032273175587321340837485822809374599158042567147002198153862527156136519009080491419375158129843050162946560250310850712622181391182710035950375950853072241929883583643110063705100622406114342369688661786208323439543304665729232446771076838251676548538918136884557506088245397694262142975897853350131275455329945331492753952854430087729036964684708966919530872130611404557274219162261060624347778472951669708411583877845955828505514427582589953430004241403457359790182248446204345234199298760925692932047687073757213031081000642693974530305741074922533683003221253472304050854667866007896574911679844381647430278809815523394962654925963449969826790617521843235111627826528127271637788137434117960073428538074015075094399115722045944303297018100319851422021184335257292451165131925108425004235149459119015336)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797548903444365166287946214776346632089719244514980757314371604377408137854347458593309409283257594,568963797548903444366744780531705341919418477142110885603034461840585828158080278649314045180528730158332,154207648806957196789066662387542930685,38182514110632894597070182376216688952010626388211109237377910618582438769569231471133544329238822419321550124286,244593529838366210039130699776166114559,6770976878200473629301562298759968819506918774877019792595480885426317977725289741735542694018953566008489216,37731410423493791767456552488519871449119248284805655387348399739517979183896446646486861834161978665976178259201,3644632099623214617723770680578,34400779250851853524535127854822660,4398207114772415540397060166968744480228348848819417013067492402723493180915550605901137572287395317997686583237172901125,36030112684215628106932723723133388537878769681594510642130433514013599703224244516448339839221975280882525054730162204161286,4398207114772507280341699602914479022619816670946050840685139335905842994696205758979430838580163764644678145198251947273,36030112684215477800207426197806803611120575164032900561100006381869371162107611625323646663295416918793487045352110113797386,5120273553921727781826602448148,1131139727535146887153212003335416702125604500543729741339404369848242573020441922458386916897651532838165,30507051717676777895601103960847645,4660951425692828086818172775418891577651985863775282328808840933126366372255695878188256225203731450306868510,4660951429521017526051284119324067552287984592215886888805379809421059913589490990542655126414113168536220960,4660951425692828119420696804241867473679998107073996151100936126329241555107243215076613249468633888246052129,4660951429521017558645354199488878006414459761127814390107222820933068734622629144816287662101705009146213666,38182514079275647453525699197664051581770940439907272018328864930688254336670769030422440077638259388610819241253,312791155594315872084196838359604719197347791183028600502775905500356207167291907147297122996969516812457371423061287,20991059121182384351387627360001056996654619419221993534112880923086241761084496752290872513774262255085541848288429971977512,38178544582783485133350558358750294359132545882241872039881480825799486740534732473505920688494835093637669268462556816717097,4337685633254698576360215866408241097140042678627887632573294073256310960999576963098435720755120242270296514115299030314,25441740133318812434611580198474393895037579007071643047996312909364377318613627304567564733995838248834468484547970888382136229646415147,19311102254584505124714181668844846,562238001002644841750976560238724777530669135584761357888189732567651760976138209063745326186289355142447,9339695328109120098723627851958044237699959267982959980374450184270823970348644027939913469437419971353359664,140912203941381378031011586011664856371,1131139728102551052559420233394453437901992868664438647900375248175624312942000965045809662961625806222652,37731153544926285743423343515682157621837534424232192666757104693040509820125295529268969099160015275059251885376,312791155337426097103890389298297493789283304506235470246873431263432240839690288977139740784405894266825557799974209,978837085067056195862012803881158037429713040241415043596872938311445418871586040052240095127767964267844,20991059103942202060589053678007346748302553670191183775401796898795233400483537289052707008926715856454266150974946671703371,127615705311688316764977675767245092172,951960969014077732362602757985976058602437995091578752026296075232368175423886162711814953056837864371538,19310735824332876508031026382452053,312791155594304672538898528256465116562756871149785633627583565166003043743606631296800112707183741460167169245558102,4605902979419581925293551221433451711621989507444153384016709462007520319026860223403527266246834838646666584,3712293296516267435852485469088142644484571590876711312604644876105660937527545556092856430595830321955349433646451897703,1131139727535159124288767102545533577461202401217296721260713050065685377723323049766567123241064609690990,37731153544918356358758908535030771388028624692790048763677982161627205187608370124852055342217390441200869291375,4605885061461644502859866883341668368111722951731002742647022944159989247296929174475694098920107544666027376,2308629782568823608051042810886903964120434,312791155337426097103790248602738182966449166390168434946269438105757411164038557269517398750918512354315292169581940,20991059103942202060589053678007346748302553670191182229316234008997998570616538582132861317175744489112821221919965854152053,853697654552987751927268894185208108595082706688486128657768697600143161074803433323767513503778140732848255717833954586348572233931562441356662,20991059129802324648728734144441383121728412279177227929346181640180845785843594546464874253562366038916486419994563510908301,20991059103942202225745595049746035418919116356069765317399344785952107140083228567471719891915127344171969667935483881174423,169926009045153278906537770018786439033242747168681941499773363167660138223495682861659571932834986332915301031243752619422889369,312791155575956683610977948013444501176877920164928985838991120449721140283105791357743197126153470750241125860226493,312791155741117701465498837535386826624737851381013935635573578837290483547067736268285435948979305906077899994281471]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10071792458630675205659027251209302185161992008240513004721311844414555184928135480637324166457121291708460185084338285132189130039347176752476058189935527807557232067806997171600828461408063499536239857851468604019269026522162980408003844646897641663565835038268923867508399629831686911118371820021324839591339714269734892619476711706512061737756128697702610214772519896113494476002235908110449003323471280031844428936361422984881012374766733641263164001044621697661323838301336013222594097996037113542720061752539867255802151904647770940747515284774963511889869532435123050503670860309001867165404496969180631813146884400627601517791448166127429664408886285686180186302459624814001522484159049769351547972620149103235031599584747799079951227215808568885607800942992632375730751755517043743193232705295331966466796850300936059066880099337119496628842977037742294169592962018223899548565001009178486834170627604012846330046160100692991018109369708091853587803203737887129037073160266257431648009206868927187066431694464601237267933057824135833297092072689202654881224056824337607828318639673854277469480671431161527296555357335378967292714694551974523226182442277607004465162631965983740978420112580271174529687177132971333462969178175473212472647818477933569711289089152065627831616325066916389636902569427334975161639971389452087201730538803176237127822238655763623122862785272521529021626802264167131985148677170749160402827556947418419379313701824579035100536622756219325665352729939921518725015761925819570209486939101022558184219247123444546023443310380322234134545104504403486152892595438090571740515071426103352477049164859681173329652056027420101378943548060549151760838084605532941903125750937636642613737949087032886122070892717684309696211203013209606217698346643792074539192217810925402883275706740313080790826203119251377854864849232199379867396513275582551421532932061391235849108273502563204739089365690565910421699551431784764102190350553287001835396578153465712464438076130712572552446968234332926736930263504616224544980113036852514487963660553821584353662031473989499844638575116095541056139422389436050002467656914417609726103311567468310275384092411299080495050923027746160425862996422136377216725176422456612140997720171210980287873757281668038416436790325168844155526568984643714929925957292653803998530612277947593641291757870220357351833260085895707768745300969279791784454311702157099908164690428846132954407740664221029760396185050830528962961156357191768141025839376543604006785684415376779895335089836075836090387003881852465074669387549451584825269163689695422255866195729259356127763485284682093393420466384693188271195233675523494362421711208988314130604783612928664402993374812592740150981061058198861339502543125352615980781170328014477484529237675430334188929017318132824035555683041822918740722294118277748373988472796255633202376850332710922105415280924922945592727094842501826146435940987012017209156333989720755566479045751119716371916540971255249171160309645258977184314882369671854642900603421356300484128953252714250885689964331089542991158862326955602481374025857127214824426792)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69453588510942875689788744387240400738658766852699693800707322756630172317760924942018416404840167401,4660951425692827956434939035814079388476150727125531808648205988897541942159362248831484003020437285733775358,22480506999276411082102053499013914739667646463]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 17404771544298641480864171785458077476409764229034279453015114730429815177782273017734687109189141271083497693260572017270864261942419660806424190908696721306226458362852427652718895315526234091478284405207567641115115045394512659456657745672991419739698304689519543838768492959194794269194581977073092759703037140818626734823569087105504742934265402060000491156512881377607438724221276011835552634918636037981758524733199133696473500578833263851241064210917518873325861569171313976707470449065415308411722377953337204439201243800181575883991487123844670136558056628574048542787728888794822607964857902625054655662841664187345895077966524258234335414036324679228847998703016912596837231637323590771550202303474419493649316063391600349554727539852071859066673756875578862582733709758670898991047369135538889141839736305610314108394955555187176372394577523682583025002220107032047260876376574694838383940189602859326764307837346745409859719490330272510858583442155798503551272457885144254840705579468321814484147532302592151369330821484411907125839133178004462942579783409061372125801028140564378968347639554964290756916788630362601017301888640676516632436360449386999159097818914979563686274027698640049034090655741942717966659696352228836244280515285529582391998340371225493678165622476520567750398644705681022491814549762890973989050439907728448806108291695172526813369049346575954900965282519161189033833061496635154908133130923635448949923613796605957908873624621714461709674481464847436983223394737019695299585504917510437825631033284562162148714822642794108543518936333902556274758849037499884516012216006357174782189998361015823158664730338374602062315199617973680928913687404772097474063705676186704256649968299163113619854870488218856991122951198118536380707373087473167265485346197087406280932897144638193916569017001069391526283935168785426155489399794664497768444456145166414750536592754299693758481912068996153087568385352309534206163610493124691268731054462827455543925064520307253364771487132961311860259856517116320498722822094350193227133669568481889105299188835173894678803460355657727267515026533513716281808194811831255301688139142934312833474490686561317401161625647399082954284037901780514726477167064921027453375549640570147123994957305765106234746938519560080895130330337879877230897328182133817468867070292746044653662492090951323668016064895425585023350710237445381488700903743712762727759922917676245732505204552011306531036989066950054118601433367169019937347144555185046633550458862382928122097187082342875548764626594015046202933814662522135729762379457408501944807733477585622785789524919929688192576234588081270974361821895339972210554509206541035865419348887985367473585663967464055898506149375616951937657760424756249271834804883278)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8478221253777206505101165086333056730793306500573692511076378784655405627951104878470212469504322]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 323 s20 14336 (Replay.Compact.unpack 323 14336 24521423759597765397296210509906793362313864771409273069383093460001763815775068263828282520975386543591445573125245334231164545526211999110425246620342142780012037645376179192720774406425354948175430015049279261122541247326086100041670871563549496188311231479626958447421209804451820334333213013942893090262600499067310734585666288145847847234778130406904582189170390373046086733002610761673560142260430584084453501129880294538186295491508662505526392710850607008189194056879192142380403157459640104958508688753045661118281695746363135056501117583570011219592802957362287612850871105588277669301909052693340867508374390658087537618456271221131915972568306013820574769909296653885150735665302302646513439373759933592427450737221133561489088336495043859486692336443081795903377427941599969953141954787759847372656385327144824134104692584795659029003865373328114872860995202199357158499063275655227952123964581847163058064724777372742182363983250095911676377320232573654959904007417255864484837056715635700051110898590704602808382181780706108639590825094529774619228328500600942373096909925127720158130940297122454540611912223147716854870222558832658448731120199395957278596671994017579295974331181101866713172600815016745664593193437771122816792993020867679094260268067976918570587087118247878957293146697415914900482345379384612684950855734858821007674698760109319115581867508620882009613145626317716520698455614744326511974025204829591175316062713368162390668210497357308373177665397648116101938544432663472810825884637526785471054933797404323512962358851417228253723017879927560893707394192990126469541723489178009492462667304911023043087193280277684397721074737664538883494369493708333424606545865273627494047277086251899243025633666305)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967247370370985213827285571631586614595652151305102168424456 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14658
  rw [show get s21 14658 = 32566525340634699967247370370985213827285571631586614595652151305102168424456 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967247370370985213827285571631586614595652151305102168424456)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967247370370985213827285571631586614595652151305102168424456 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967247370370985213827285571631586614595652151305102168424456 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=77 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b48,b49,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b36 b38 b39 b48 b49 b61 b63 b65 b72 b76 b77 b84 b86 b91 b112 b113 b125 b127
