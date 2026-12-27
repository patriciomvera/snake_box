import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309253) (leaf 4374789)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4342023))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 48933166587913) (leaf 57729259741193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 663578176264753605751466967044)))) (.fork (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4309261) (leaf 4342029))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 22, 38, 70] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374797) (leaf 43433863536647)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4325653))) (.fork (leaf 4374805) (.fork (leaf 30238650343447) (leaf 47830836387863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 48934106112023)))) (.fork (.fork (leaf 65426780774423) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110813211)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 17044242358287))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078338053) (leaf 723006552590849306451524206596)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4309285) (leaf 4358437)) (.fork (leaf 4374821) (.fork (leaf 30239724216359) (leaf 25841275035655))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 4358439) (.fork (leaf 26940786663461) (leaf 732911281978543932467369508872))) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391242176757252106)) (.fork (leaf 4374827) (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238554634722770956)))) (.fork (.fork (leaf 742816011366238556284191588364) (.fork (leaf 742816011366184511439194325004) (leaf 742816011366238556284191588388))) (.fork (leaf 742816009595297080363077369868) (.fork (leaf 4227373) (leaf 4243757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744465411428859922)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358451) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64324987297813)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 34638307680279))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 4210999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325687) (leaf 4358455)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 33539064487963) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 69823350956091) (leaf 35738356211759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 106107234672701) (.fork (leaf 106107234672697) (leaf 106107234672689)))) (.fork (.fork (leaf 106107234672673) (leaf 106111529656383)) (.fork (leaf 106107234656313) (.fork (leaf 106107234656305) (leaf 106107234656289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106111529656381) (leaf 106107234623537)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985)))) (.fork (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4309317) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56630151012359) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260167) (leaf 110507965620295)) (.fork (leaf 57730333745221) (.fork (leaf 110507965751369) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4227401))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 4211023) (leaf 4260175))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 831958574674898568059919368208) (leaf 4260177)) (.fork (leaf 4309329) (.fork (leaf 836910939368709852820780105746) (leaf 4325715)))) (.fork (.fork (leaf 4342099) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211031) (leaf 4342103)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 851768032564776548909739212824) (leaf 851768033450251791294591041608))) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 67626206978075))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4260191)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124802288115811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65427854876743) (.fork (leaf 886434585716887172541300916262) (leaf 4211047))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 59930565173291) (.fork (leaf 67627415068771) (leaf 61030076801067)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4243821)) (.fork (leaf 4309357) (.fork (leaf 69826438324271) (leaf 61030076637231))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 906244044492249402425136169038) (leaf 4211055)))) (.fork (.fork (leaf 4309359) (.fork (leaf 4334095) (leaf 64329148555315))) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440393843) (leaf 68727597867123)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (leaf 921101138278652443468940214356)) (.fork (leaf 4276597) (.fork (leaf 69827109511283) (leaf 66528440377431))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427854778423) (leaf 70926621139061)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 70926621139049)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759)))) (.fork (.fork (leaf 4358527) (leaf 70927023841345)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4596271) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 78624276406403) (leaf 83022322917507))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187435657) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 119311307055253) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1005262323854377006304043515926)) (.fork (leaf 119311441272983) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 87421711769627)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 1020129090227928585098253926428) (leaf 4571549))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122606218076303) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 125905692565637) (leaf 1039938548413022026771641434148)))) (.fork (.fork (leaf 1039938548117874121592288608292) (.fork (leaf 4424101) (leaf 1044890913106860332580175134758))) (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 130303739125901))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (leaf 1059748007188411278802929418284)) (.fork (leaf 1059748007188411278803332071468) (.fork (leaf 1059748007188411278803332268076) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 131403384971407)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 94, 70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4456879)) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 102816619602099)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4571573) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 106115288719541) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472891) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139101174472861) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691388993) (leaf 106115691192385)) (.fork (leaf 106115557171265) (.fork (leaf 106115556974657) (leaf 106115288539201)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 119311307448517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330736837) (leaf 118211393167559)) (.fork (leaf 118210990497927) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 119311441666247) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274377801))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 1129071441495734758279361364104)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 130305886871693)) (.fork (leaf 130306960629957) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170440675999679115264076)) (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 131406606491847)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563)))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4522451) (.fork (leaf 134705007206611) (leaf 134704738771141))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 139104664395989))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 110, 122, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 122609976533143))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 123710025179351)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))) (.fork (leaf 122610245066907) (.fork (leaf 138003676356763) (leaf 138003407855771))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 133606032564323) (leaf 125909316427875)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 135805190037703))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 131407546245347))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 131407411962027) (.fork (leaf 139104396091627) (leaf 132507057873101)))) (.fork (.fork (leaf 132507057873069) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 132507192107241)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 135806129692899) (leaf 138005152948451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483716307) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104933028069) (leaf 139104933028053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136904835801273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140459))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 139105067245805) (leaf 139105067180253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140203773386943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 4555263) (.fork (leaf 4588031) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1253401) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1466419))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 11 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 24 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1482805) (leaf 1499191)) (.fork (leaf 1515577) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1728595) (leaf 1761367))) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 25 (by decide)),(Wedge.Fifth.gone h fit 26 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 138000320127021) (.fork (leaf 138002199175241) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 10201686040) (leaf 11275427880))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 13422362635))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 21 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 14362001419) (.fork (leaf 16643981323) (leaf 16912449547)))) (.fork (.fork (leaf 17046683659) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) :=
  ⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 62 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 113259361976336) (.fork (leaf 117657408552976) (leaf 136349106503696))))) :=
  ⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 21 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 17046855806) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩,⟨(jointC h 8 0 11 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 21 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 0 35 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 0 59 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 21 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98966247473176) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) :=
  ⟨⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 94569274638376))))) :=
  ⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨(jointC h 16 0 62 0 (by decide)),⟨(jointC h 16 1 62 0 (by decide)),(jointC h 19 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95668786282536) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 117659019165736) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996))))) :=
  ⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 19 0 62 0 (by decide)),(jointC h 21 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) :=
  ⟨⟨⟨(jointC h 21 0 32 0 (by decide)),(jointC h 21 0 35 0 (by decide))⟩,⟨(jointC h 21 0 38 0 (by decide)),⟨(jointC h 21 0 42 0 (by decide)),(jointC h 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 61 0 (by decide)),⟨(jointC h 21 0 62 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261375242286) (leaf 117659421818926)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 138550545711156))))) :=
  ⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139650057355316) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 16643981379) (leaf 16913031292)))) (.fork (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 113263120072776))) (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456))))) :=
  ⟨⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 62 0 (by decide)),⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139651399532616) (leaf 117661569302606)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 138555109113976) (leaf 139654620758136))))) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 62 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3580043) (leaf 3678347)))) (.fork (.fork (leaf 3743883) (leaf 3842187)) (.fork (leaf 3858571) (.fork (leaf 3940363) (leaf 3940491))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 41 1 (by decide))⟩,⟨(endpointC h 4 1 42 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 4186123)))) (.fork (.fork (leaf 4186251) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (leaf 20200947728) (.fork (leaf 20872036368) (leaf 21543125008))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 4 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 62 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨(endpointC h 7 0 21 0 (by decide)),⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22079995920) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 26911834128)))) (.fork (.fork (leaf 27448705040) (leaf 30669930512)) (.fork (leaf 30938365968) (.fork (leaf 31475236880) (leaf 32280543248))))) :=
  ⟨⟨⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 34293809168) (leaf 2301971)))) (.fork (.fork (leaf 2433043) (.fork (leaf 2433171) (leaf 2465811))) (.fork (leaf 2465939) (.fork (leaf 2482195) (leaf 2547731))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 19 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 0 21 0 (by decide))⟩⟩,⟨(endpointC h 8 1 21 0 (by decide)),⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695187) (leaf 2810003)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121171)))) (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3514515) (leaf 3530899))))) :=
  ⟨⟨⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 21 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580051) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940371) (leaf 3940499)))) (.fork (.fork (leaf 4071571) (.fork (leaf 4186131) (leaf 19932577816))) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 21543190552))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 0 62 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩,⟨(endpointC h 11 0 21 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144)))) (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 3088419) (.fork (leaf 3121187) (leaf 3121315)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3842211)) (.fork (leaf 3858595) (.fork (leaf 3940387) (leaf 3940515))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩,⟨(endpointC h 16 1 42 1 (by decide)),⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 4186147)))) (.fork (.fork (leaf 4186275) (.fork (leaf 23019716648) (leaf 25301418024))) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 27448901672))))) :=
  ⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 16 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 62 1 (by decide)),⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34159788072) (.fork (leaf 23019749420) (leaf 25301450796)))) (.fork (.fork (leaf 25704103980) (leaf 32280772652)) (.fork (leaf 33354514476) (.fork (leaf 18859016238) (leaf 19932758062))))) :=
  ⟨⟨⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩,⟨(endpointC h 19 0 61 1 (by decide)),⟨(endpointC h 21 0 42 0 (by decide)),(endpointC h 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 62 0 (by decide)),(endpointC h 21 0 47 1 (by decide))⟩,⟨(endpointC h 21 0 55 1 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201193518) (leaf 23019765806)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (.fork (leaf 30133305390) (leaf 32280789038))) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34294054958))))) :=
  ⟨⟨⟨(endpointC h 22 0 21 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 32280838196)))) (.fork (.fork (leaf 34294104116) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465859))))) :=
  ⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2695235) (.fork (leaf 3088451) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3350723) (.fork (leaf 3580099) (leaf 3678403))))) :=
  ⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3842243) (.fork (leaf 3858627) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 41 1 (by decide)),⟨(endpointC h 32 1 42 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4186179) (leaf 4186307)) (.fork (leaf 19932971080) (.fork (leaf 20201406536) (leaf 20335624264)))) (.fork (.fork (leaf 20872495176) (.fork (leaf 25301680200) (leaf 25570115656))) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848))))) :=
  ⟨⟨⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 21 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 26 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩,⟨(endpointC h 35 0 62 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 22080503886) (leaf 25570164814))))) :=
  ⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449213006) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34294317134) (leaf 18859343958)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 20201521238) (leaf 22080569430))) (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 25704448086))))) :=
  ⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 62 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 21 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨(endpointC h 42 0 59 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912407638) (leaf 27449278550)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 34160164950)))) (.fork (.fork (leaf 34294382678) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 20201799800) (leaf 21543977080))))) :=
  ⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 62 1 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 21 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080847992) (leaf 23020372088)) (.fork (leaf 25570508920) (.fork (leaf 25704726648) (leaf 26912686200)))) (.fork (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (leaf 34160443512) (.fork (leaf 18859655292) (leaf 19933397116))))) :=
  ⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 42 0 (by decide))⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201832572) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 25570541692) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 34294694012))))) :=
  ⟨⟨⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 61 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859671678) (leaf 19933413502)) (.fork (leaf 20201848958) (.fork (leaf 22080897150) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (.fork (leaf 26912735358) (leaf 27449606270))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 11 0 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩,⟨(endpointC h 62 0 21 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 61 0 (by decide)),⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4309253) (leaf 4374789)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4342023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 48933166587913) (leaf 57729259741193))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 663578176264753605751466967044)))) (.fork (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4309261) (leaf 4342029)))))) (.fork (.fork (.fork (.fork (leaf 4374797) (leaf 43433863536647)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4325653))) (.fork (leaf 4374805) (.fork (leaf 30238650343447) (leaf 47830836387863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 48934106112023)))) (.fork (.fork (leaf 65426780774423) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110813211)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 723006552590849306451524206596)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4309285) (leaf 4358437)) (.fork (leaf 4374821) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 4358439) (.fork (leaf 26940786663461) (leaf 732911281978543932467369508872))) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391242176757252106)) (.fork (leaf 4374827) (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238554634722770956)))) (.fork (.fork (leaf 742816011366238556284191588364) (.fork (leaf 742816011366184511439194325004) (leaf 742816011366238556284191588388))) (.fork (leaf 742816009595297080363077369868) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744465411428859922)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64324987297813)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 4358455)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 33539064487963) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 69823350956091) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 106107234672701) (.fork (leaf 106107234672697) (leaf 106107234672689)))) (.fork (.fork (leaf 106107234672673) (leaf 106111529656383)) (.fork (leaf 106107234656313) (.fork (leaf 106107234656305) (leaf 106107234656289))))) (.fork (.fork (.fork (leaf 106111529656381) (leaf 106107234623537)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985)))) (.fork (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4309317) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56630151012359) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 110507965620295)) (.fork (leaf 57730333745221) (.fork (leaf 110507965751369) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919368208) (leaf 4260177)) (.fork (leaf 4309329) (.fork (leaf 836910939368709852820780105746) (leaf 4325715)))) (.fork (.fork (leaf 4342099) (leaf 65426780905495)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4342103)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 851768032564776548909739212824) (leaf 851768033450251791294591041608))) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4260191)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65427854876743) (.fork (leaf 886434585716887172541300916262) (leaf 4211047))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 59930565173291) (.fork (leaf 67627415068771) (leaf 61030076801067)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4243821)) (.fork (leaf 4309357) (.fork (leaf 69826438324271) (leaf 61030076637231))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 906244044492249402425136169038) (leaf 4211055)))) (.fork (.fork (leaf 4309359) (.fork (leaf 4334095) (leaf 64329148555315))) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393843) (leaf 68727597867123)) (.fork (leaf 66528306159669) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (leaf 921101138278652443468940214356)) (.fork (leaf 4276597) (.fork (leaf 69827109511283) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 70926621139061)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 70926621139049)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759)))) (.fork (.fork (leaf 4358527) (leaf 70927023841345)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000309959160538700495509815316) (.fork (leaf 119311307055253) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1005262323854377006304043515926)) (.fork (leaf 119311441272983) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 87421711769627)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 1020129090227928585098253926428) (leaf 4571549))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 125905692565637) (leaf 1039938548413022026771641434148)))) (.fork (.fork (leaf 1039938548117874121592288608292) (.fork (leaf 4424101) (leaf 1044890913106860332580175134758))) (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 130303739125901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 1059748007188411278802929418284)) (.fork (leaf 1059748007188411278803332071468) (.fork (leaf 1059748007188411278803332268076) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 131403384971407)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4456879)) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 102816619602099)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4555187) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4571573) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 106115288719541) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472891) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761))))) (.fork (.fork (.fork (leaf 106115691388993) (leaf 106115691192385)) (.fork (leaf 106115557171265) (.fork (leaf 106115556974657) (leaf 106115288539201)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 118211393167559)) (.fork (leaf 118210990497927) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 119311441666247) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274377801))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 1129071441495734758279361364104)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 130305886871693)) (.fork (leaf 130306960629957) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170440675999679115264076)) (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 131406606491847)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563)))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4522451) (.fork (leaf 134705007206611) (leaf 134704738771141))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 139104664395989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 123710025179351)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171))) (.fork (leaf 122610245066907) (.fork (leaf 138003676356763) (leaf 138003407855771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 133606032564323) (leaf 125909316427875)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 1208304440340565946931072008296) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 131407546245347)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 131407411962027) (.fork (leaf 139104396091627) (leaf 132507057873101)))) (.fork (.fork (leaf 132507057873069) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 132507192107241)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 135806129692899) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 138005287166179)) (.fork (leaf 135805995344083) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136904835801273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140459)))))) (.fork (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 139105067245805) (leaf 139105067180253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140203773386943))))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 4555263) (.fork (leaf 4588031) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1253401) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1466419))))) (.fork (.fork (.fork (leaf 1482805) (leaf 1499191)) (.fork (leaf 1515577) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1728595) (leaf 1761367))) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 138000320127021) (.fork (leaf 138002199175241) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 10201686040) (leaf 11275427880))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 14362001419) (.fork (leaf 16643981323) (leaf 16912449547)))) (.fork (.fork (leaf 17046683659) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 113259361976336) (.fork (leaf 117657408552976) (leaf 136349106503696)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 17046855806) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 117659019165736) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 117659421818926)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 16643981379) (leaf 16913031292)))) (.fork (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 113263120072776))) (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139651399532616) (leaf 117661569302606)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 138555109113976) (leaf 139654620758136))))) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291)))))) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3580043) (leaf 3678347)))) (.fork (.fork (leaf 3743883) (leaf 3842187)) (.fork (leaf 3858571) (.fork (leaf 3940363) (leaf 3940491))))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 4186123)))) (.fork (.fork (leaf 4186251) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (leaf 20200947728) (.fork (leaf 20872036368) (leaf 21543125008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22079995920) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 26911834128)))) (.fork (.fork (leaf 27448705040) (leaf 30669930512)) (.fork (leaf 30938365968) (.fork (leaf 31475236880) (leaf 32280543248))))) (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 34293809168) (leaf 2301971)))) (.fork (.fork (leaf 2433043) (.fork (leaf 2433171) (leaf 2465811))) (.fork (leaf 2465939) (.fork (leaf 2482195) (leaf 2547731)))))) (.fork (.fork (.fork (.fork (leaf 2695187) (leaf 2810003)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121171)))) (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3514515) (leaf 3530899))))) (.fork (.fork (.fork (leaf 3580051) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940371) (leaf 3940499)))) (.fork (.fork (leaf 4071571) (.fork (leaf 4186131) (leaf 19932577816))) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 21543190552))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144)))) (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 3088419) (.fork (leaf 3121187) (leaf 3121315)))))) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3842211)) (.fork (leaf 3858595) (.fork (leaf 3940387) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 4186147)))) (.fork (.fork (leaf 4186275) (.fork (leaf 23019716648) (leaf 25301418024))) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 27448901672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34159788072) (.fork (leaf 23019749420) (leaf 25301450796)))) (.fork (.fork (leaf 25704103980) (leaf 32280772652)) (.fork (leaf 33354514476) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20201193518) (leaf 23019765806)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (.fork (leaf 30133305390) (leaf 32280789038))) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34294054958)))))) (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 32280838196)))) (.fork (.fork (leaf 34294104116) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465859))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2695235) (.fork (leaf 3088451) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3350723) (.fork (leaf 3580099) (leaf 3678403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3842243) (.fork (leaf 3858627) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923))))) (.fork (.fork (.fork (leaf 4186179) (leaf 4186307)) (.fork (leaf 19932971080) (.fork (leaf 20201406536) (leaf 20335624264)))) (.fork (.fork (leaf 20872495176) (.fork (leaf 25301680200) (leaf 25570115656))) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 22080503886) (leaf 25570164814))))) (.fork (.fork (.fork (leaf 27449213006) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34294317134) (leaf 18859343958)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 20201521238) (leaf 22080569430))) (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 25704448086))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 27449278550)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 34160164950)))) (.fork (.fork (leaf 34294382678) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 20201799800) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 23020372088)) (.fork (leaf 25570508920) (.fork (leaf 25704726648) (leaf 26912686200)))) (.fork (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (leaf 34160443512) (.fork (leaf 18859655292) (leaf 19933397116)))))) (.fork (.fork (.fork (.fork (leaf 20201832572) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 25570541692) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 34294694012))))) (.fork (.fork (.fork (leaf 18859671678) (leaf 19933413502)) (.fork (leaf 20201848958) (.fork (leaf 22080897150) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (.fork (leaf 26912735358) (leaf 27449606270))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2795589178279578608743152335584827031729545696354209435652,33103031866896808222679354279858204,42512821916204311943080085215842341,319035490701483669138864181300555681839,32453915510862602248068972507795544,249914985269416724659593102111327424680,334986226650931676194744017943636218121,186104251976621770942652866670885540108,334986226591490001536878426763342647567,186104251976621770942905088043106734352,43242988661935772078342186262139154,1633491618855266675556297331061085337686291,41657524977320113908159717963498964063937754140953,265862476172014914599720371986606067994,30506011848043777960030395153748253,329669314529127008725412001644814012702,265862476033365626952860601650311074079,43162096766047774152942870219264288,145238757665,329669314667782341296265542130132848930,1393966071032167256493725532365818793759012,36997412993723310739679069849522470,291385510879342594234781991,319035490701483668991164112528150106409,138792112426,139865002283,265863855385792035113829416911774421294,45110475893359959425771834543509811,25151445801897602761269621222478134,138793161015,140940972344,2733473164185317259833700913467,3347527697054273456135469601084,265862476152207873676006382408867254589,265862476033365630199739766799394672960,144158921025,45515906152365159449172146427662659,43650142401897039155247632450916676,146314006853,43567507215594198805125342282715463,3030615042274273091762011050312,319035490681676628067450122950411293002,143087341899,3387150241382492752300443734348,143085310285,138791326032,265862476152228425857607645678338052434,148458934611,145240330582,249914984625687902164637519580771422551,4318229862674610502618921439578,303081428020921273522829946884962128220,25150831705056463090072494893896030,36997412991305459100454209546621280,265862476172035466486209758873743004002,42837716812101885105776616469959011,329669314529125803340808800614519148918,24016036927774563320228413881651577,42350800381901707335984980167823738,196739374353835422318540011134037266812,329669314647975301553143237041748185469,42918232394773811676058716882440580,2911758289621937579575088451974,265862476112593790500142607371321479559,2613538739826554216375616409903186559635848,22717160450618391629140803428028809,319035490404374431752070216153469817248,2177956703320487600371318663738645553877409,265862475864986437616253342092771201443,203420746917864091047025938971967549451399505599744814609789756557524754210829529516609962,284475319283472636693415046357110362540,186104251986504738042100789293032378797,329669314529122173022133543128115188142,494487705428296436656476597,138793685436,319035490404367178935148418506528133565,249914985269416724659593033935431438785,13551210841411717536142576578117552773843959766483599222882501948333385852039165221325710301860290,13484461246539189096067732149799750979253510601761558807365023065456172629584192797222188943413699,14485705170125410356979146075447846980778237388934202270282355491532422966383509373771866584912324,15553698688085865398181180719693974404027724451313224097493058538507766558462339077140366311821765,1572719103111136857347916539911262916493447322800727933713366992934321619833041427111982141894,1670496829975192194012482598953340748161870380505528333169605453757791552371754377625360404935,1654200542164516301703832244779934615788785637219286830367718448378930182402470763723984736712,573440552435819642924536512260476393611720898764637630568095539614669051504413040914096906510848724832713,38483200975584932243470292908577416764576703056936233427880922747248284481823831027299087392365143570798596329930,4697656369089957528873923974317685709782372616622736350475760151383843490464050204022307796462454761455096267,254147716942719528676150874269239191498573537746241696117309730593169643808910383627375052,315254382391991764938508639507066198135412351442421624241200519145457946475100825770206472527591081344317292525654477,82160985365846323783935298185273523361524534384575722033287639,319035490404372014638426850633068843481,265876511609364159655967186876778418650,40242836246227191659959081829175772,30911897677449162782012993228083694,30506655569610208934367595385623025,271180037251692686023308927341597299186,133428187636,460629222451125304910582264,147386044921,146312434170,265862476152207873676006382408867254779,34887656123796634192825369925980670,249914984625687904083603392175596638719]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 63117949199924496441593645929466999943142435091420562867861082823560984866191751937909533902991143664532102521506666514241986938161499903696761295362940504979760344474981227835165743403999179454892419811814966613226309075378111238567299612697954582772194329638159387777518339134050497514386926026116918582564364443641280625339083404795349434554416343638933238417312357957753621656665031858258007157184973599302185703533396344529303173733822024167233034720278858726138509786568220350313842976409545575760987258674433381174410210936506200211569217264885920975180054151025210343892204412165106615909092088424528142263420166483890624908132764219765580487410397427605251776371125181060583272188225597586354331371589987609483249164443564669760988143059295439549756808477634751993939323787990018326635427144592402844960328132714321273371905510484982964492811992717066743967008279996692869374242057920182287851758921073176559453461973854018057702403073055910809289801889585040130047507658096744720804266600228637791355145908010115800361673459768117547523381863258742614963215090719361563939679278738607678824321256832455958792329565989730728326863864593558163627299847134501081137821867865315804912913690392455118640608827795419559634552931215935220005616003799675704966693741223792470199836433371045823348401305113593286726314896898849305547232997928460308145093792319727516611849491537142833830263130266555208887556885854187840577277316287048037996645271151756924668112443124985745985598112631184635816050113612644595863362274962946207243663604428561066623528824176617507504899408414675934185236147661589252572685312636247916407788173881457609657909396151476114841096323776460600634036812541239011240404063035625677335163236476531273304510094446082480872850053768857848259088593135551072735453285091680303997184278256103444963847790400403832343471647083461936408373822767059017179466511463299469407972768190726718577788748377990666064222193121080444051999342652618753464545091158024639570233252334913400717094522424508920337255834379952710769662292775198611554359080627809593487101116687916380490836837699931839986063118294819131309447550273228772626895497964836218436907475797272596684570424270009081899646299567851843793367618792520139080934512042037711986883840225314290482487684339745310313902113966567641303223665341175782630915897154257852536454512368634888574990450352576529095090130335176649253654309517672030595748621070148507547159048484390668615557809693562239412625611503056714539261840666462723904213075059413688758254904361088421094215416814250972317667913601063668692964978327304166689627690167082704371382774746379081588512103456347479740102953420960292791100712277949425190369062784324326097767528357920946359253223505241670133128747189678940905857906686848902988363078470308781726586419655944236343327684385372194047908165746600339198747974944561150460225597306517367778639130541923066631299880726486891981446582363899850598530725883967763549326494061949128125752453102051837028364640540051667139951737788847380247165123978613290180985778756286312541810348293028459694041716094349054327430219005898061217891899161216468902758103312905224256433479611278086500687484441200806825401098367783369956597482716632091817218712491076834055679285289711508884672827070909182461241204796239008385201763949265259463066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [56226991077920275010059,1611705573869967105698885752560502811300369,56226414581983599497754,30912303818500688910586557763949088,1633483645677554510311172474085611565093412,34888270203713845317000629931151914,196739374185465904240951760203689398831,196739374185465904240987789000708428338,146311647798,196739374185455022727911539234283033144,148457951801,329669314529127012709926804134576001595,265862475865002155865607695309296112190,2177954044864248402634360007842559567598148,40242836246230734011422724123497029,303082807254493345407579024947864146502,2204200255774827544091134703318170146419402524837168171410570532234179822759675806028835328584,147921375193558116279865962411432438183708832279712022880140780307783130661990511167919180621390811721,303082807254484882484119864774075093581,148459786830,319035490681676628510171989515533554255,2253089119206855210161577399839995222284637766285150641425837903018684973953995886977236865617,289791500574969112472936587887525335634,146312696404,147387617877,3228670945582637651057015198294,150606615127,3070233959825051595825392325208,24502240267035117713557344344019546,148461097563,319035490681676628362688115515474317917,265862476112593792714022118791179670110,37971176629834854715421888327848544,196739373710082420864938738382971081313,149534315106,303081509170366727872543827391292904036,136649413221,196739374185455023761055319146969141862,2177956703320487600371319168152798935650919,303082807254484881893733980223261905513,38944762012252738341072510657761899,24016036887874255726649669692133996,311059878991224838306049052215945597552,45516262685145530513867681840501362,2891948832027248034652402881139,329669314667782341296265610300122206836,149531955830,367552312547652443674024111518112027257,265862476172045137892784690305381700218,265862475864986437616289366491743654524,147384472189,150605435518,2674006099871630507778622296703,265862476112593790500142602972738097792,265862476152238097264218605906458841729,265862476152207871757418897952702206594,93547390278535246495350042754036640556483756429958,329669314667782341296265610300122206855,147386438280,30506011840787713978853240725082761,33103031891077095934748576775836299,42837340469862738669863241236419217,43486615319706200879726026239840919,2232718759443510353822573608954329120612075657157326738345180217779600791106435308531978080925,2249015047254186242512721174461604145900487404306654228350269341374435841504542002181445259935,43812461040603688641230389485769376,138791064227,138790015653,138791195302,138792374951,41944676733798531495709248820712105,41944914447302065171209562179834538,41945152189828673927506035142103723,139863691949,139863954094,139864478383,139864740528,139864937137,139865526962,139866837684,42269195287456958222492404841288373,42269433000960491897992718200410806,42269670743487100654289191162679991,145236660920,145238495929,145239282362,145239020219,145236923068,145238889149,145239806654,2204200255774827548614815369316597826357355099646003630836274251488639452909748594645410517695,43893531317140859200334999466349248,146311385793,146310599362,146312630979,2220496543585503432781282268825445171707814271986495661415659655829014873157782499678302507716,2220496543585503437304962934823872851645766846795331120841363375083474503307855288294877696709,44218049870799285927118155486925510,140938351303,140937827016,140938744521,140937695946,140939268811,140939399884,140939924173,140940841678,42593713841115384949275560861864655,42594189297145527381072347183256272,142012093137,142011175635,142011962068,142012224213,142013010646,142013141719,142013403864,142014321369,142014386906,42918707850803954107855503203832539,143084917469,143086752478,143086883551,143087211232,143087407841,43242750948432238402841872903017186,144158659300,144159052517,144159445734,144159576807,144159642344,43567269502090665129625028923593450,147387093739,2236792831396179321471429834332720196996226019135823151420748779423849923555889193327769686764,44542568424457712653901311507501805,148459918062,148460835567,44867086978116139380684467528078064,149531693809,2269385407017531098851724965347270247573049513434478131430927026613520024352102580626704044786,2285681694828206987541872530854545272861461260583805621436016150208355074750209274276171223795,2285681694828206992065553196852972952799413835392641080861719869462814704900282062892746412788,42269848960903835281478738002481909,42918886068220688735045050043634422,43567923175537542188611362084786935,41945350216704183943947613135672056,43243424431337890851080237217977081,42188679704785031652210304428806906,42513198258443458378993460449383163,10385237520852339916978208663147260,10385257331520041161886863639712509,43567883557833345241038717516255998,95714800934034795188991086548042126079,119640904858163280901259622433476842240,101031712917174458680606314789163766529,164834657259547664938235198895631110914,42270799756893072633023721590887171,41946301012693421259463800241984260,44461577385755643651822424773628677,44786095939414070378605580794204934,45110614493072497105388736814781191,20771099043283620086169228716380936,20771099043283620086169229522375433,20771118853951321331077884498940682,170156843362579415745898321648043168523,170156843362579415745898352436516950796,170157411299761297377598508760310223629,31023891228359317465350448519194237243478215018788687394199982626755964211043810939662,40891873363218994328232229829513999,1654200542164516300798654367445990328838373994932079983262024163614915265141499660806360929040,1646052398259178356453580584692352414459657055879096534102175667169942947947289159817161610001,22718210241905592385379408646771474,14485705170125410371811389558370485799022968936257588782104721675456779879299937778549231356220179,15553698688085865413008900963675862607223484788109523727667864091482814832665622439535768934814484,22392612161006119100650665973748501,30506655569610208934435771281085206,3723877189607836879129082041111,3070244848864453459865458381592,30506655569610208934367595385099033,3406956073380423191238185063194,4654951975344502349295367426843,4991683760158820860556136420124,4991683760158820886948710454045,4991683760158820886948711502622,4991683760158784831759117456159,4991683760158820886944415486752,4040897443361007893925282976545,4040897439819106924385876054818,4040897443361007893925283369763,4734189810298395324043813131044,4654951976229946064833425904421,4654951976229964090227051664166,3763492480381300689683561190183,40891873370475058129241213127889704,4318229862674610502622679536425,4318229862084260642467617575722,4040897443360881786538109965099,4040897443361007893924746105644,4040858754192879256252285457197,3466384448821147227396076671790,3783299521305050712456902415151,5051104882929962842485103203120,4575714142308998702820923478833,4575714142308998702819847902002,4258801487528998338447463879475,2990996125904086208419263091509,2990996125904086208418188563254,279156378920697935011847119112842122039,4892646137688395506226247963449,22717160450618391376939224295740218,3070233958939589854893708088123,3070233959825033570431766565692,3070233959825051595828613550909,3070166259093691435659924542270,3387146614605051960198850876223,2773092081736095763897082188608,2773092081736095763897082581825,264533085590115235525574396691014423362,2773092081736095763896545317699,2773053392567967126224084669252,3050424501049698372590720652101,3050356800613450093205633241926,2891948832027175977058364953415,2614616409171798506208734876488,3070233959825051595828614075209,3387146614605051960202073674570,3624840776211147409582807520075,3605031317730906067128516219724,198068764460375793728781835811732689741,3307908780684086572791647114062,3307908778618033211142551573327,3307908780684068547398021354320,3307908780684086572792720855889,4258801487528998338447463093074,3208861486807248399025861432147,3406927058127680724413459469141,2654235329083688194112900698966,2654235326722504952678078092119,4833217761362263787724288037720,3684259481425906158219733635929,2733473160643470340087429075802,3723878398533908730527935632219,3723878398533908756916214698844,3723878398533908756920509666141,22717160450618391629160596516934494,301753417108369114557421737496029631327,3723878398533872701730916668256,5031297842006212819711761978209,4258801487528998338446389351266,2990938095398691344568707126115,2990996125904086208419262305124,24016036887874255870778056203440997,200729086443508504259230918422594786150,3723878398533854687332407186279,30506001937267399695828636403503976,24016036887874255690620872673104745,30506001942105612235952505587766122,186104251986515618374639465939916264299,196739374185465903798157838248115868524,1633483645677465335101701434026762185347949,32291636424574613711617968346076014,1221353543926292782081726249414979082965652575416226672,199398154735203475227950520508493468530,35374939035030409237403622839522164,2177945402285968901788788544664274152723317,30506011840787713996916018015605623,303081428020921273522829814942761489272,206045998535569964918463532534218822521,25151356598886822672937838188794747,30506011845625926573037897893188476,25151356629110853625134667516384125,33103031893493618976058963810030463,34888270207340622775844516380742529,303081428020921273522902015474116334467,102823138180,16876708003264511321536722106848135,41216391921714895419078755432960906,4697627249674012208236188738061042065722862489534450797246768448123815370332275774363481903435664118904263563,271180037251713242632687267437085234060,329669314647975300667699521503689708429,13630809339458528983141885960885136,249905248999732954981413646400721425297,30506011845625926320801134388351890,41378651200962255659681161739211670,24795162489738342732696,55639722121949175288730,41472622673340239647644,25151356602513600131865297724052383,199398154735197429860928588432487322529,40891873363221060489675871934518178,251163777524260808823218580780358266457970800529154620229435727488248593116536681336935334,247185191632982515685975522795183699737167151322775838489912015673103317140436414332670888,2548196547170132843283053141561040324662186,1400899021321301292185862732853296189269058085550560171,471342678669130975854173126450820858784991299512947127220377484185426857137070,16815698448429446380224534760488753492738020277,15659525655501925509137795014300601,16815698448429446380224534760488786478623724479,24097998442554676169981207371682756,914752118261376951810047260848472094675914,2582556511175930774418373992984974059844285793520251798513265687159794949730980570291601689444503417044473006780116898767,40891873363220765539929073771058128,2941483366530176263968804377554,24016036887874255870778056202523603,947457776992273698936703288209753755620308,3138748439698822351143627207897035612669799578315847209941,1723459765359888827731781520853556900411255983932007216260441386186545836015528343369553548246,70000067436010653085697701238393114035179452335800609751403823051623879879499812268951037601489884122,4991683760158568623784039519195,573440552435840013284299864541983782447974723388402820308092102278983953423137942549250215792914624680927,34238985495089327314007140776121312,40891873363218994166102643244176354,30694478365452695750578505420792423932226797933540,70000067436010653085690286021553439966007254708844732473418970512935899121567482837177525867484025830,3724022261739514582722989003751,36835133924361464179372770690438120,1611688953327247546187051095222266043143145,40891873363221060651805460668355562,175755920610967310222256269048404811150533945988079,33103358710874244301639474783458288,40891873363220617767842298336121842,34076706411219190236621586443637747,239228019850425929411489406824834566295559852910018275010864592042812765188235880324142069,24989077512599129068282980388705270,24016036887874255834744861137048567,167497332467755364138630339294851765241,142242000547817781380734565951855662075,271180037271510610083430685961946895356,30912175072736603231053363565302783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 67065820002488003021882067959487434959463306024179740024153356995475741624394294639651229656955493695036587343656019052404045955039151567250675502389312750432144042273053442980938911280802180044165208871383245255273983571159487223511676330364005743243951728995752825266811286053577001798811121170341442693015478914817093327745563475492080741004433326976931954450428086935880275877235251954537974487662491456640723240298203534816451002715989753466550098159921972308935262618051814025831251930845442595435709325318632576051875382467209340630690813271277629868137831704330462857618063162429566910876301097272349400530933292720768300412967186492721355549330549416557518552857483905623144539233904484324453241474439794150334168163880521407908586392731303027829829815434023788259487034807952109483405138186449492361258356505072175604555552195474980047435010777939461069276382734006032797551777788197540559282326670990588340401655493680836011959206167498495775506487523668766748952196745079045034790385121726979363185192015031263538807093251992510768757627250041871327352346005680427278126634534592664196794974828588315060311728070617221084899779466418987085859362252959624493602634042447307570046089078337838400082560871170537422056086626005195995564925328081411340394628272896622006485191261749798329421214165088171202190647384323161068601594431561699189072531558326884759190475166262235199742642056810960579067577428369910043068338034279173914502658420925308303653630204179914795416232809660967383461081587651591813735717444869106444711559754249299444525882386492745703873947866214211771078888710937224594769336005756778173113185249121594947045478191704975511199728828404597732845779732022084544153895454914843760447664098628123683331474395731914233597241447421199796171731485386906079634751231018741858895414993405980433004200600656735149868059099227353243611084101096350493379682397883885052739648517967313494546573080628974411946080439201073201502115035505597449889719963015649031902498155203240892024429938331825472947089194629762841849367495691404833854630169070351891692492454489692421598699698408388091413865552239254147182554190852072524567479620231589476216149814673928221960915619782578453192944817827421316509837154221133707566635888555493426211818848672484951735537455598366711783551381083299310396908437853892579478133663354023107676480350857114141211396699186814791297675649090951608031891420506430915457265785231404350967095086405657797645080496099936533694668427414510726923446299043146860840777232290730551234666581437038434702674616721273065457192483792410035680338241426520986465696244955334845256312980987852175248499170585509842765032713162693174918028108716142672787330164856415416579293778853878719901280993314375803311717916924477352493641343013830701680689276774707841038289122553269907641492507364300231369770205774166600007297909566783360098038989015322540717201121070985337701226754292144596996917118792960048750710648701661089741256934000535222677180397553766736734787255374208680227001753924415082041409993775958939536929489911961136561646661684057429164892775030776564813568648827476885224583289925748267586155510635953304083593584765796478795568088696180886118596857508340456517065495515356383689236211327902009594529041271713892963865191648019608275847744222082348258999517338886841270950027641809582312376269682489943496478065832666889496312541397967131713664639170182114895976690881477079846903931135707901544389768802294688670347287755945415223824590537893227201786821168788277835928819361055869556024560787498376995686274957673176945060134187654499518557475972735616334588808871313918711162637185051058116151661829750282065739412078260585705639178554208411529749424466164809745164427668722119461198073414804271238970519249656033072100894290296429465711694015744541616883331331604905159465301552285859778471073406059135194976704823130279955027015507633735059363645000216147261828501719746044427406876332641955285803489318866222428427630128367497529954281814625734106471883263354707972560161563217784765859873866809454918221720114533597948370228770530002477797955601727591083382195762113440872236273494508710758031378619878733614612420717122179552895688808608363028893158420049073148542451090782095893644840031176172525412584694408367726140854970741189735846538514144401059142458433210349867013287183049)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [203420746828921291176301884958263465808327010052609239355151185706505281403333477285762049,19148843016445345784024781799429125,227292262176591049999760232869310866133148905290881929792293456597376937259935079311348743,42594724084819185943080543315039240,7672371099083567741851553449635536957056750605,30506011840789780518678416636679182,36835302298715835594094147522368530,34076706411218009645000869032334355,8000695291791742361742489188711782208265420423223900965785488439283311548122713951525495858189855720827524122,40891873363220617479581127268865051,149091008780065036875210723805539438836380535886876,30506011848043778176238359223702557,264537061606031335744268153004509729824,24989077518643758166356126262236193,233260141013508489705624819847072716214354379100450102401579024320094851224085479817745443,41216391921714895509150751201825828,253153070469899955391840109772945549818372625132344011099197583395821231104586814839067686,1654200542164516300798654367445990328838373993835819945342821008505147347389042558745962878002,30587577290922746492262432213406771,354244615838900884223001227105633670197,39025891684520515013292452289844280,346269247864191388985578384743951602746,24502240267034084713908012895900733,40242836246230734011422724123431998,23772113184956777227649297989833796,40891873370475058345394204032373829,42593892126243182842902128254620742,573440552435819642924536512260476393652160819769846999467240273622749363926389805834060673833706646410312,34076755928820761651832582408606793,119644637841643720801884393238174110795,4460508412449091100293974130459481088507089997,20121873694116767672762243749450831,206039913505679739674562059976401785938,41216391921715633288841709183964243,196741565438495168950199081530099504212,206039670235603112848454643908271084629,44715231907040337171545,55635704398676391728221,315254081778541169887855469653549809100272847355055363976257068612213590352345611100325709174119288093923304437978209,36601366995458328400996,3564775285876183650068780881533522638340150862347949296111191994231127858597074022,1625682038495833495590896127809906748680785501036042276229906644617535533626888181472750474343,16815698448433340652427142258928121605387293800,25151445801897602743217835827500137,239228019850425929411489406824633404800883632874996402684125986753063705063829726451733610,199400832379793295355993326545542648939,21743495796511498496151558281073772,33103031891077095880720776557761645,329669314529122173022097514330559353966,40891873370475058129221421918590063,22717170344465528053488332883367024,38483090878692385884825708492001568117729506639338858160823898949599785257404768681934542730483902452327311217778,33103358710874244175527688758629492,33103031891078276688560455571510389,4040908327973623587412740674679,2613538739339776394350457057030856751715452,573440552435803346636725836371786245992293730405047939231246628135330387059007863524692402913186006176894,3490668348764301284997695451127962377314058072161939335125939140466063455627515010,2232718759443510353822573608954329120734675302984671727246898699270904697414882689934667814020,4040896234435188279295571399814,40891873368057206742193742165054599,41216391921712681521544140972004490,338973910638282798364162168546458571915,319035490681676629395759837846738834572,30992789678530975436446945351537806,3783443397644864483310413223056,348278099692785807195385091746758464658,380176407275923842260080016913644009504578146004178070,319035490404372015228848794768568751259,30992779772592809514175487809623196,319035490404363551419765759679000482973,3211666669366701461346791100682493295813825697,196739373710084838716505899044113192099,4549820300882783025811615125787954563738866853,30830530399283615249887734573733030,374188634800235528824208565794431372605532233559250089,1256606171442917419653837920011365417588323205573798382626169893268642966798892889325156287815696337343659,1393964741804171464323854989101182344762540,1256606171442917419653837920011365417493961743319396918302477064241119238734558062363812398896683799811249,41378651200962255317374604710220979,30992789678529794556580458625995956,40891873363220765341790485939492021,353595011656118440685056017081438377143,21410109356661403869459862645504802267019089080,32453915510862602247805088911627450,2613538739664294948008883855871606810219708,319035490701483669138738078311966053565,3763633938869511260075741549759,319035490404374433523083748017005663424,25151356598886822673028008880936129,329669314647975301553143237041748186306,1898644859385481617798938105917463697170835545423525845662581065854835795003127701815062697155,21824526406976074435153575544984773,40891873368057206742228927343400134,40891873363221060489678076327498951,40891873363220765341790489160717512,30992789678530975436446945351800012,24502240317810002155390567042979022,184166245466987527707668448957139101836551691113679,6154876281482291610777537947851024582776945037676667802834,40891873363220765341768498928162003,4991683760158784831759115326676,289791500822561956476607434303891150037,40891873363221060183424497788556503,981873346420790777589646252755808890103416147543200986,30506011840789780032221487159350491,303081428020921273522829834733970789597,41216391921714895509150747980109022,40891873368057206490020751139935455,319035490681676628510171963126449181921,38482962429329508009870858142196056602401689608627683185569609055482678260747156280227428027616122849058158548194,12359480849659569071463988333881177217119441423316944950618,319035490701512684686700505707836347803,319035490701483669729033888670671705500,1043087262648003258228392806650755194521213731158974847270034306821798473465028087375506970019,2613538737392615547544770219309152291820964,2177945404801146180400909287307710673982885,40242836246230734011422724123497894,265863855385792035113829144200409945512,265863855385792035113829144199872943531,32453915510862602247805089448629677,16876708003264511321536723452794288,1393924860826240670270822925940309957744049,3742631934944701326239385914506867264802773558794373202475798843267282425724016051,8544930106934894175499301719815891192307397102912551866651448796793114053705822582017357540496820,319035490404367178935148418506528134581,1898644859385481617798938173317330365047435032091063563211657749947696851354558904574088320438,5422347146567456183,460617562613519507898078650,4516266421989107334582192281021,265863855385792035113829408083469047230,2613538737392615547544770219300356198798783,319035490404372015081148708399950599619,6277859095411388773106804141755383582658322245651067770311,40891873363221060687834260908545480,41649108590296837572996178067827243460412172151013642977572059186860538388682638727125863537382660370628302208635902729131466,2613538737392575929836735844478061504370123,1383068395146485173266904384701846879933902,24989077512599129068274180000224720,40891873363221060201438898713957841,2613538737392575929836735844478059356886484,2221506865165955644604127453975343400064471,13045745475603641712921596667935706820156638837999758546396,2853011780385303424781479387309118018885085,1197407569992621785689112292567490223501408153194993119,25151356598886822673008211764942304,4318229862674610502614623294945,28396621437383982880448229996860898,40891873363220322565869733393733092,2943948836627406061170542579514286872836806118,4416004939326467561873454040683637246882059752,41216391921713714539212268707157481,4040893816583549050037758858731,30506001937267399695828636403013100,2613538739339776383470124752556788217288173,319035490701483668991164022366317581806,2177945404639134513342579440723014944560623,2613538739664294937128551407282350199936496,4697625006921566639895959796368082629260197042097158614802374321530172655706074650141918943601034769671394802,40891873370475058129219214572819955,40891873368057206489985558176896501,27747505066844585657968791237891574,1646052398259178363691138342192026540322078148999400781817334881915963903597570144889924490743,22717170371062338806867940534883832,1048327955238861088915746945888198769567485919830237413916136352173601603826083884753765268448395554985468,137394981068106678619490004677610706138087346607614,3050435390384248141810139534847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 668638360834691742678865872834057132632888293000180828040889933428919119071552709939005739746473634899911408022079210460734621813966229072498807335425708294796467275130921927929603288735559864515727729662740910020235274223638881788713933703152469271937934265664675095147436014291952835569118222741434905499253302040659990502686967137090019067816452260528846431090810166157291121970366884053479956720520570896706534086096402561078844562555389658816497875887223152133115603219030031869451810163564665703993237749774252339657325300292743759459118369095640436292633324872071319299780421631400812173340387597494826544953173659137184313343589903922593740959828854582080512891864349991044096538247207318959433681300976811698000120080555486823223543097246258386394615538256024093339598170953366866309802702541207943278410221408114135788855775038001188886531911531450938126213839669286422984667367955725585358357548186206775239408742712529361286032020854286198783931094039431181798406444718677057356026670052192305528578656083050830841363989466108719593004303124578938006427648948008964360601642228334659740200269017177102244086611200751701441209804751165189524030842658088759300450515834364113543210826300423478612585963782391977699786737264350403990528665808059348725570194899205379421693642221672216922694676783772200747201196500664444451199159990762650216510875525622179415937312491742701720901061836091990336329437781354860225997249206935831302505717749060839110678450455310994421076732769111761025243485512594171489042903129178372282148928617187624100603249168261386675003635241266468714631366317211375650924445798804307103588641989133175729282365812317301114895500953367022822874057923780704959852415019271842120307754135492747237398619007142985704632210190280951867409876882109293705399962898234923125991699928630991585898510952327742614309453453564598052044957817687969834916865546774492130296788659621102637597578140663697883879176214138316050451054559396982623246433886375534008762690310432545078077421025341237116156837225066944527724442163188494822048525459414865066152239751019153851912242673362088218780299716000356658597046290735657533651174297023919462337994200248644024070913408013657150918907200484158282251279715103984107775774740055984257422052603127315910791745756677820938898789541138797209792246917908024599617807901787137948910982694496318416256697554351115672542340449664799808796212101609124195687487124854095327761988117036700341506820564643372838557533897648353665946109057041559453026719200168463784356231210505746625722063090697131821306939198793334638378602042763308192726150377523080448540041919508105433239476695353518790333696977381516722349642867559617930892084727142290415301322994151143875219794125378570349224122526285799318874707292751089468667551327246534148440132626858695503475407559344838834737869419627444644220804931956592756111708568800722354766667487826691886200212206540743147201283780558319899354162023231793406578167430828283231300258114266677885925657086153675824348156381049300224388029088788679478952582995219065282030978809353865756778684180499464800083464584486968053270360702139484058097009872602458537676626397222325321680978707116100479042316590321616636682682888441577871205703649636981801118916789628440262969617171379113790881910930168551472195156146961488032737733117119152694338700281465222511925525325193023774066601261950972266719411321811521919218203946886908935435626126612681196133358142673113049180510113238786842671788437634836564283215392166659988552074966141717441051227889262963092090652608802)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [573444380658670333654820134327634653498172376883263333415517995678027796083511797376304700864933575267841,22717170354137377494408116400952834,38483200971107083564305488474472987973188474211961104783891447678856588625129183847765787018555288153783597012484,41378651200962255659681165497800197,41378651200962255659665772335011334,343611360027678467343618696126251767304,37971087502988024648448987171001866,4654951976229946071430495671820,319035490701483668991254199913860306448,41216391921713714629284261254567441,329669314667782341886561420658827859474,4040937340422406845862823630356,159317506259678829891143126767422125453718011450901,329669314647975300667699457731209991702,40891873368057206490011954241607191,2613538739339776391932605417801598402303512,2700651025758591793023111652680442825938457,186107578707761549158988788058116888092,41216391921714895509161746318104103,38944762012252443229196128323901022,319035490701483668991164094934085015135,319035490681676628067450105356346201696,40891873370475058345429388405413485,1043087262648003258228392806650755194521231694841108495201718861601847811788329323531317286626,573440552435840013781926657787568117147171025104329354650764189876000648544080523799239081911554304120547,30830530399283615249887734573471460,319035490404374432932787937660447495909,319035490404374432932787937658300012262,41216391921715633288841703815026407,4991683760158784831758849021673,30506011840789484884316310222444267,33103002156336307969303137751406316,329669314647975300667699521503689709293,16771848274915366012720954539729816705060509424,30992789678531418158304713575732977,30506011840789780320482652052035315,3027317444893302139413638432028284020659956,4040893819092900780786527540981,40891873370475058345429388405020406,40891873363220765341737707232859896,40891873363220617479581129684784889,305741587804222453913696440221962737402,334986226650931673833344555347921770235,33103031866892675971851859368384253,33103031876568657501454156169385726,303082807254490927556011996220332709631,33103021987556781651715175823447809,40891873368057206489989964009051906,4697647409290769804017564360647993327902200341070608626833570318790079314725382713731481939267797159009326854,10691886244382620162457751429670048125261695659736438413063,3787096097211830745282037172750203421418429232905979179066950555526321067505751816,5458375943586420489,6791441433288087306,2060145019929749903983484868368,1663917155695621200561049802513,359067793765890657222760210,201928777119691931249835738213621866313278075419411614421731050406255599733065931259647763,23853123972656866553195402505590548,21905457970150020451226353882208021,23690844888787910067430565584410390,198068764460375793728781835816296093465,23690844888787910139488159622338330,26286993318060046896767398479763227,21743495815855197053701161524238108,21743495796512383939867094728939293,22392612131991751801903780575942430,3773458871183667386603192719135,3050424501787514074752730404640,319035490404363551419765742084935391010,40891873368057206489985560592815907,2177956703320527214452576300321596512933668,22717170344465823363538493326464805,5348200810620567461087694034726,5159816296010221388152397010727,5318272621038750063339484911400,5159874335076400882013458011945,5120204632899912386988392814378,5278660957928441062175480715051,5120262671966055852052971722540,5556140887739887628072771786541,4697647407376458164514209140002410834606928799784169002389221065531299802869268939686268353515632647580686126,33103031893494947573977835125315376,2052697564505547653836002778307406487197489,2052697564505547653836002778340392372901682,33103031893494947519934639596869427,20446451717255293473953898838628148,2052697564506023028860735139029302324074293,30506011840789780032221489575270199,271180037251703569454864601560876422969,319035490404363551419765759679000483642,24989077518644348462157684579407675,111664076936203241040031828792402253628,1043082288444200949157629604469713280310961560414129866531942064941511277158585363803268454205,936568737681099577862738404155463601231679,149091008780065037605456717042326952270141921433408,1592405056183803951818944812885491337569732450139051842,153389502005515646090797219788919692057814159956719447559076261409727370931486406938887293012334352195,153389502005515646090797219788919597696351905555255123866247233885999306596659445594998373999796819780,2613538737392575929836735844478059356886853,3683346385255195434182517570182419055981899326645565233687596560255230903348369223,3475846961341924811983478365046850325108839514124737342928888569713050575033603912,3772274709789454272267820086669091369213210674868777186869899984773308186911840073,3031205338670630621556965782613488758952282773008677577017371447122664157216249674,3386918636807665973898175848560178011877528165901525389746585145194973291470133067,24826798475877689233681513030195020,27422946905149825990960751887619917,2654235326575021078678824130382,3723874771756449886634237400911,40891873370475058129219216988739408,65803601433731127897626039295072638801,206040644029019903623022908975491159890,315253480368144412294148164388177578763724852562471272379933662484016370016445929492673556532867368570962013659338580,42918252224787425195887812453504853,2613538737392645261733671389052576612751190,319035490404370806155329021205692815191,20988887943554716454589599048434971467080535030304199791820968317198830791602299950354672524175135515975092356368839455551454530343802713,40891873368057206742191543141799770,40891873363221060687834253123819355,24826887625700455607336920120661852,4734152332860045432391905285981,22717170333585490824861846442579806,9220421163822180017854325777271344176956984124184643868517,319035490404372015081274842191508805478,319035490681676629395705783654215063401,30506011848043777960028196129511274,303082807343625028236126541080311371627,319035490404374432490066106292582225772,319035490404365970009328808287479535470,23691013248633252951205545903232879,40891873368057206742228926537701232,40891873363220765503867293818197875,3070233960267755421604531345268,33103031891075767715147469470504821,329669314529122173022133543128115189622,40891873363221060687869446086891383,27747594227541633876099684167784312,40891873363216485354821440067245945,40891873363221060435632681776355196,5218913427593462513109308766714880529023473536,319035490642062548138609643643456198529,348268039597815355338288729511734613891,319035490642062547105465841740537665413,41216391921714895419089750548453255,30506011840789780518678419052599176,18056808495307387241194575489676811301722269565394534042942378953199042892321935365375213445846921,315254081778541169887855469653550294804552087435076640959264091184402870057423959816206642975508823286624234628454282,315254081778541169887855469653549809100272847355055385369423398963696403931650770996921730973917520361731277789337483,2613538739664294940755328938183831761983372,353584951580955029456525739244800513935,30992779772591628634309001083590544,11419337376152924266270156413676780477431158678,42185199317174813712763308650823349887249151716975618123296845932198696856,348931598722219786935161185063677269914,329669314667782341887047811617607128987,2613538737392575932254587519736114725263260,348265037206904216298512341443082000286,296749918037592283256314193903377695285726636734640142763117549457535563569058,65889364111673704970863354315557149907776909244818721911969701,33103021987556781633753555751704486,40891873363220617767818108812826535,351586159847331052477193612985072981929,39593719915587217542358865932457898,25151356629111296328960446655403947,3723877189607836876930057803692,319035490701483669729178021463818508205,319035490681676628362598036925857142702,11419206699748252973273547053889551777571280818,3114405128404368115794575498863585692045426717101557880756,15543211439967756147637199578185241479224390867607348798397483690608565365560540501996,30506011845625926320801136804272109,1393946130340362911776556036977102693996526,59460827296920820355150501429657162094005705915736329411467248,766329989401294343021010104073345918255879676664223743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 238721438416130839347865926536470504732688730777454576692604964118403168863216888928680816124721800653672340692058183295459883387079279238729875256905498789141511055755325449194313360675877765471988099776090703953623122906062743733270568178716813210045418522114801070964970040457512277988837126262237329047842254139236435697545163089501754002852804544473951500082187361696804537673609566819645395273690852005216432576980469764668617377633452467812331438498158366029307883453289112414775883809861760127455248933970325606223862364988111759539038475285360937397781680322417637030562782757193914690889044732450664209071754926275447255468674089809626061704124759386376170175477210325345459885435912252745370759479632890639847190246557389752579943260498295907680974357725670935475173007819752906878433463856201730159444066521775901660319796769869792296578573829642618253988822386512760840541131349916964015592586820858327917889166098021507500311761408299589783752974827807738747268580413491968702533620206101947419832195695255126394584814121035162938585074194876239569361123125170538360554754656920356642323996393380917817845583267719707500655008239152850805784887017524016199337010253635038687642582642317817792796853065109977948466755543111604577759154085291480599710373163211615724686161975630216247601984414853749877341396409827494710206008468111260486521682783305382022213184214727093949577690371863569463796326857830465431146456807203540865215569667768760131043719408998182434243350047331964561540258376626291180996512280576340800821845498451244889263925380468327195751755140836728272928668805636324693846786370406237788496134793889899132223383611474088149479200445339036387185242697904177961838788355102729359169917849653243177096208842863907414826556975035974609894450510475139301998565140037441553916124876372553662834963191960550170370901423732774321133242344759792258957240915800507429649520079069922753342233923177520247071622230888509195324727330896351255419029418546472999087676153253607843572674940549619221451774407373470949067540852768900504193934989840788130673399634886403278599035339774946474364982824589405257319077778843847547380985925774919988289236884388652856777381103687497852382469119792140290667155880712657672579747396476960508728407367323654284441449992207654076733814802154233398486653791584663697812667799203238843158754325209169253488063818613861173053880064274135635285505973191108376896072593284181710815534657600914541425233598060365947765879369806814998529725784596915023930952417133429952761772978550036272819003059877313132308405135388713900904564043982771862139906474826636629768831360544147403628709966773842966214855683839904138265909299473686211882140516846883872020743226658050699286851595842627627626246335766522470671784679903265497474680568744207828511602708597424046043601349458759775352340475730808244853687151418220423320987483670233328160188201346204961731647039205318324628094076465512874971648869435516190122190733167402683298833891985184363897801475919850660017054187993692182064178136710564600897716334554452622873022783952175739512590248594868145086907945232305495919911309681842639225174214032674371579375134641354846145956929889994679220859575494809390464603250753133590789028845704849653098380921154085206904863301264941376361471159176434560881474089815770125010297915976655784717426591968093084487798722293828309696388327961684205134513502582644577084051490797700248875030933026787862388250032281178874205569078411035226102396108159526656974188047907648088574033195534471208373168242785036014126310330574783397648178913729321600790784332835841093858343809102847427144207482)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [127329988116209524656361069825675651991835943957930187817091335086817160766890490281957408,303082807254493345407579062331259492385,1898644859931857243737424407113562358464950237916702769145995306206908035242194532029027588130,41979636579618715897778949535364896438615812607148964558454463601304778015567292466728223181137020539436731406055772820871204,142237781400592817451453629440527669285,21156252504983489673246296940980483881167419049296975014853397450700462980932101547363458706015975470419315293045610722629686,372869224510927031456471472890807588920,41216391921714895509135358039038009,30992789678530975148183583850993724,16054320649131534061187657037105641748122534923383166200486510523041405835880349527970818688555074,3030625928657181679599436798019,111666835343909337667209485619114022980,329669314529127012709926735964586645573,149835219577743252017270972453305255169687998282778655018322868665505832343019764722345447832347482182,1227450118780872720525483806337476650336604109603308240558300863461677450809073478022446679667835698419783,766339489697182103237908854102037318498819668009556052,82030447150218559910202254921053051518463294480674564889066025037466693894700916444218359506429646954,16226908237829729717828490520270957,30992789678531418158304714381039726,8043506453878939731175049648435426764239652612422752114800,16226957768730665740421124818311287,129132828792,24502408677655787688965722352326779,8043506453878359890021816369293685173908588879390431090812,13782289708773955664460085886636428032787337398261120539094718984762043396232711346309,1393946130908349620932789491050531862812807,8926152039459014417728471069418556535054937307836848674955,2696187211640892872305604800912832100675209005459078126136595797088413,339710811823014592576067742,1393965406418169356781791440947541104400544,319035490701483669729160002667262515361,7945354893303730358650767282969337130929628946589064206499,1419776810555760439244008194331781530205028319896622527020092835127220685761392088267755659306727996137019991493435177533269359040697,15543241082741827837584292675237014281000154818946966956320777324626527732876263561415,5504970121663204878765143486906299974884015521694489191544590439153234843478731054591295870003656707385956552,319035490404372014933664860804813428937,337644682622684794134325004786367895754,22123733203013410323652672254360021283907246284,11419353720341901900725604656254818910616361166,2504635087292190342452736448408576963516623,41378651200962255659687762567567568,2967267591337741304600777894913235848331333398338193168594,3942829227850901640995960041522040355719261147411567730309374986799616428714596564,51427535037852903489586633834951181151973215893526375043963097,1393946130502671709835888945679659172632794,231610794641891796080646220652031602592714438401153686943899753926781644314843,231610794641891795076236347280123266625451586050715551749638237162968239053021,2700651025758591793023111652680442825939166,319035490404365970009328803877353429216,41468604950067456088289,1725635716051836405838693276455830896361808390206009058356040403359974,2613538739745424584005638087542856827476208,337644682622688423273183280483014449393,2700703530345436082490594225624477364394259,2700699542661448727742975514203296523360532,181237622377307785888422629446061373549537445386549,2786595441529701806182591654997828965258719907455290391334218463867706213346154871,2700680933469507738920754860904452598536593,6394106314968193967263577913477665902444960580087638261960300387261551062029319262359324719601457243377648930490287031879506936125056254094254119369,5215249577886183703230043299910472605865496821265084547987221831498042330882055245678714941065967715101695878259722525135,831336472175373239618569373119029668942793509993800467349862216732447529487146550694615972437556271967871285026060142450990220181627510034778062557871708653,11630811632072789447672363009418471073193230865924989598355295485480446911061154609155920621531034471214611616798689307311242971858442737,2700667641189549889762025822833849795090941,2750661649166793114742709892704394490938851979226093335885721609286278565538364915277017333672078621405513572234159204890503897258495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 720883270188596322983740994728191068481827788676758214968571794219941337010348324506652585306782262538985976949545483461824170867123767711511886699867267262900642796894116778124294201410359277504571300543360584282289782152894139296774464571903669475870664346327510999136335689603160034586565991627102799027416863854303330948933569922448491289385020850705404762204947888352212224015864430394594129577955820635344154130136339336318930014144706579967344958529914793768461177649631230509123905052836347822020615142003011797959266054287506146903433180271854572419307438831691835300022861078509543447739502076482033576309785948398524767925439463135462128346463155518531432409982386455074727427657128438824777841825432888977630568075631218664711552942025395422243371044729367456781174485622390672307515270163203966536344318025167614323944944600643724688487778284581360503406003238109109955652436186313203460885169575639333773719993793181002682148488231893881691766069016570765590982211753226000763652681526965900693540864208830094519793261896308173498736706730452711500824642178086703007446224010282886033475893219544823027036828855295014881590412491682516595954271643441837847830077577663730731400746026501356137651328315189823979302284035007515664784235813931466496694829468495521792144921402323129426651718936812983780635174456806946859974066447815591210686979855693439738179239457540530216919059565778810271930493143381309732427623372297058535324399816007403953441565835273375280160116021475192123565330241570885290380189572049255514644297414249693609408562337183410025261131587081612933863160035174971045464486133349480257881426203945295574300914102549015935859283329360365101161996488541580164175465005973986687382966794020917223649589673722381973060934987198588901380148212820419044984839800559695439211643199898933771692374937983945962633987979893334692987460069360703062759395892848642847713440212862254593088220283673433507032084662221798937161287969440173279639681033497633584272728110355665029993277121207301464667104177476609151077893423553512673676115832555697212205654227931806543170959623014675542649965777380935872170099854261584725210404378731048560836436902500378531924644125752541405180170472891333551093654784923882752002866756612498583430366308946098575761572940188471046481432403080449953238270240448974270941202937062564262998177665497373003418598829491024051786974683361133249346145999467821271693809889786521035871691260406319038558248235384491126491803522038706084154443266322445996602534108574280991972648583999826279037686159278602479086711957462664508172355410244724417041312537895379458467814005095618514349527889682459244779059758592834444808024698054753545716073352076504821593126191461280379132175286093662197388994198054210809329515212936910850312354629645096979754032252250055236993804848186440860888919276898575696358593224778561567062513338297182266471906233194877520780621354964064108969578389254233848196151394799059769438990031806534445751423472769764134100150313699100999871683307586449801464846305347318)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [249905005630645305594903428385948310125,12776008300748285719172212175508065496342262917172655364786,1547501512941655631819786535140562089823844020479400714,199398154735197429860928601628237470501,11630811632072789447672363009546945072443050921879400015241659999168626954163970416239296761534089010544108842935598460626936635364318069,3390072630955189865107300346912896542901902199,27098517496472559311170319352798073,1393956765705792320978557390338190117968763,1393956763758651253407024027407768362425212,343615741612568160409747186292697930660,2814902813908429049165974065099229397883814,2700734102589339135555670490659352651176875,2613538737392566026316421561435860163894202,2613538737392566026316421561435860163894203,173312598944794974441414520284808741110462410847391014975682982174588847385065727523165069905652700870448919360812360033508629447,2582558973801061130187131766748558597422576101404888702760568618523090733578650422817209942480604422790928496202036124625,789893615784898429873294691960341834518562817642453411248041565139,21410109355994518122849551654610209794427657172,55790046249456906886801983935210179036163242877770302751007865819660971749090175883037393677761398436836150296669027324955483878170157633632090124627214752477715433,923815797915282172819108418547899514163689057177153957446194677044474697714306868579620022452636018238273701472534963709077690662400393629244402,104714646679562085091200976970303834713289245005184025704265977725963709660355108237953952531875235655608660726502450152844084846715452811112135645889801315741810478608105014456294700109372413,1559622843618379348463354799398696109178976039361387519]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15674363028156754995527944597827768016887951263877296492386538613220992320128533300168153898022036849464080900952339569366442396595595197753151411674102113117841803146563583719577863718707335633122441617880141996786951886951138088795287668246212524918526933615168942601886722845769464011761450429053459121827254272259623421988843186726405962464402824591326840977008363940594719346360692361059204593687962530530519829175601991316957543788708765387088838686661919997114413705321968821671244496000903142386510343091265383338285777634202425007096759323529233798246210263028584918867135631548619082435524443594362883654905152185066326326301280654945068929670381229800672881843855980743149696859937466407987048091343257177408859437698406383458125003176063786612789905939135299889442545274247404353331596396172555915737035193844968855620123846713264082747090192449545812955888508269981278492674810044984914784520132510715220413652328158750141241312865218657568228688711859210312987693684580220959810692201522809333856212429711198207403173496577012833258569458216038232392923295732507832925042532539692787765985183935639288152868870919585072543080589841024720574453762442247828785721992043643941492628353643449366330604716631641132224407184128932365906519302975062596115476160464723696024096513761438268025395641041520317917931154086463019528826109921889730643797866733854965730253707684790562133606922273071108339241925847799061710384801559760102789343468627472176962513198814929303820546201200987692324576649724295361518640122361451782393271025129201910701671306195014939327988433675044501804292856802387039986736921358572118402030632744928369219577467121501663679249614777169232052915926029163038712443897762008378886280076113545968721243642999604996405560982314124410495746187833871215942125518862278799720112587083957919177279036604917178877555304501193459551324553673638595660301986802169127304604613954957220311129398762970768810051991250507709076193169977571769350183860847515417291182637056021616286630703143433735981315104115230029649290909869227932347537647061829531743088606179457000533596998048903993386212712564976516243516216022916308344149662900398374065625743191195556181169352000890014995966104618011286897758139067471990222150799988779951005874511472679271694625276305633603503645809167282115881043790635588971625960313917499884593141826832141337676942750284556693230854990240517325988095377066370725083512646859289540654245916225333698164451434819319822044288417713849615729729329721958230168967899724802223960340284845473864078757375693966381321446383413023865783881611361240795711669561490100484659781468269578739757045382051937978701334365627516107374328476659515053771982777386874681836325971279121569384100457293987305208919365513951186904078205665003342209078402488665179172715860978486258940573395170848958138386315855201908368081898908224431015217201664)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2896566593230623144546912490841880675818528,5504970121663204878765143486906299974884015521694489191544590439153234846137592743879267800533353947421842495,24989166718027760777728454232808566,319035490404372014933574755810274188435,149555026402185488368925382456721808532,383165542741449534703494916543023989431546056927091873,70000401249176135152995383458412716340276817701964669723782302810051375289003323150798638827157167266,65892404870181389533522116709146038571093838679662483824811185,26612502229795121375705987180403891,319035490701483668991254199925939903669,99641929076152199557901920702809113606222227894163592361024717,8239677858657891761725852597291989975598384179374918474959,99641929076152199557901920702809113606222227894163592361024721,76932172335778491162584339768360908195566952560718322065759366114406326379324028292580863558421605562481165842960539885473020996454965541628802955844830,315253780981574844993546358249155951639299458763517113795827695258925167661843572919376611836879030149820521681886432,319035490701483668696016220542936816865,93547390278526605701942403742290073570357656558822,93546988777994099916727408044159383988030661074153,93547390294870793949479441731888302373175064927476,170159439758626917703765564599658978676,13168039841140007493738044841929466229642734070234106404251,337644682622688424011053025839210470818,11630811632072954832713680621500641348845008067828258958272219076820798205915376653977208429524612411160193939676620316714402839066156491,346466753460857387322203593223254959169109730000101974392140627354984245409811171526027048715141713207422127865731568013789045500165846657486578568082198381304167374335]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 30971116804277535771187550610798649993315868350561423527204187890855912628506993575342582637385709198994966118868390156319712836462166230343051546573846750522751916306023605680124880625817674710353097393853899689482901423652679276530421649020543595221781315264772396105062304337818550770043208143051925618743706935411366240938051810270607911148855558350431225840910700200899949754112515028849464237424236036359494741512502225126780737912704007755494830878355612348323740180899238229265506561753342164145089552831751762696531721752235257003222678557788907280900824403567969244000232450583371084440649569835794652282175353009896436403390281588540097072041113915213272121098187918213320399323738547572287262461679535988320079610289795418286013851450222596554296941003231805406421765318203753953160734682640323295575066690849884530080480389628048924437245091909759127104779195807466868070674657813346648371276738694153679797502767688102995301459551925549535788168393910363359630322734525751587561297693915930379866199772977673013598714062747982554976847577532939786618562604709763287966236533640105206157589133166971805897496490378004232091557815110529843905454567758373981579015960051537112078784392245273265310429737992372280995097154725900714838078707460681913873518385228641199523499386907409219390174685958663764548409488659094738485932951971510703339110863574949472334542194707946627236980393926631749225254023002872880926560865518288630125642392578354716510890167534813703611417109335751794775339672780401173313162025002588677179028395735610297177948118635043897670629571541346225795353478398898678810974073758478888831301012091925002741808457289879594596993189598392317370204435260210783677996564795987228757973575006130460711484928165531856140711306291170224467154427871298347342244231393698534088910281724927474278765696614607925496735557301967968322989983251465697510390388744613606576325399197215881538626416013018675716140983973757715807624731552254803018935424469748732885752915555156611264231986595199443820890776337445058190673672426633585444592315984372031031857961482344307759677568674535449268169493656024458834643540928300609241552227219015606478396728665779516905097279540144884178891630583686538116882967186777825573718388488226202496456294852156526478991787214887518153078818381555867553491180219991908244700816837376242367071686792028712062668715432373882480138764405206919586072367917161270657667779853436763917492780740760706346241308600303666763837533806902576077178099299605839633654410747512781214290098366803554351318794816887442165283169594866583717825463845190486146642294583644656991119790893817192497486762889108025374987708997785857716880658462529333737147784584376690513220638631407839635539880387219470353848092748841972550618999392755398839779581200804737488926763312526331048527466171136193427936762552932481443528142842350699699363244167932875766804747735783854822972049559294031632226453961)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [255220490962651269420967493818868632268549323373428270619005247510218941268518469062125570331886448794172716265210201136190037529,6866406204478059493411815941750762856383396989411707166242,541404747607975161201562491379022442872830799835996540228992081453,8438462911337139104350621743029808,39593719915588103040117599519383094,1393946130340362911769323544058582438256190,7969479700605427160773240057499432276581241839099417042499,365738353137847487587035342193892201963468587862678392371528374446492320292303758078630594173701602042210701921066579,494839581403569184850671275463544403826993662962044922080920503035805891184711990604482629428059440125948453995261924697305103354142456729472310374225686560597946244699,6277853105445857556941304435388825990661899884423926881889,4998122482993864305936093592269453040453487750340407176132966042883336521862837782059844333136305354998515208179588887770785065521869909527555839238898215657067,187010536725200100940366440005033059898308742926926321934505550161857086870963081239961255,502850088102591888684945135515991626172676583931949950126705834351343096480588510585433172634617977186380726470962921512692613928117937984663044416084221613,841170201119260176846987826247473673781672670329773761,276465658252262371508467101207235846151412817160738550905466625769,319035490404374432490066079889270775717,6890698620807190303723368754990975564062332635241448054700,3723877189608053087095567917002,21410109354665290077528892648538943690019381196,18535807241610082305338484391324035981100347736433986218083720310643262258044013999666919403238675851325758813312978517469486248349933517,350926576738760529049529517756816302030,319035490404367178197008307621928607703,1897366486981738938016533014784658742924952914579200054441462464171274603237482462,397746335146586661657354208,2226977968570360118736327405117301989253093,1393965405119906975262113462317281180655590,315253780981579327764073687243979173456572084633901368844997772619933715095260468854660814545082741389698281582469097,319035490404363551419765742084935393258,30505982130228394749449904517259245,93547390278531258811293363364217947839908564443119,319035490404365970009328803877353431024,1393964075891931003431941160713708928770033,1125539691689748458884706715735645171548789262101258233,30506011840787713996916020431527930,80356661767205337177484018213261928482985783280803992182464508,18423931273075751124513396389799775671301974316701988910666943567175136821236389665168201605455870,329669314667782341886561352488838504447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 892528148567541405051180956573544760977976294147008289504941387793595552572051187300175942968115184148430154407469859774774224256571749682003003324638480001933157757335114964304375215164880459983287104630724708947398881250134329761781011648666261202171401170041284830204321779946206551277306351425451012178093531935884086189703415787718813436719910214544994589613450970299887888728323272788669048975567099029433356120119270861421129624974808752129476791056177280708732753895390879083097831966413296934562920754663424843880064034639616341628452159227189606160489522336093745553568230805323786522062524653456431497817761362793589502404852745314851976218621916369944853027130083567253083248024957665570271229335887003307759730420531481944139944601770643930985575306951137215160271628990780175447816164953061538933654090888338588377925519157702524777988447538181626150902748750145790286906869560659376221317604062522970486430338428350430460991789511454072714118549983092350451035920067563330115556365841594896814911019509851052645554480448771410679486941684786640869749547634348285528967276359656825353824479079594635982393670818118071769673380195724615712402222941904948459291066463794887120778650205054662751438998837910229866266511625735417795466827057350524904617649469759238526395656595511071390654218041610208839567131474980109284276479622150660320500852904059678965025222872674800704823797537597853360429869947660628878955968380820381341898435531752305119181914672239853703641008079382392898321886303177349485376902108496786729199781730974530512375339344870399376058176265221499578389670685510377525031017221860833203358571638080248693442612611859087782064241733750908172421354677970608262478552398362266094452278732161869299487126572161001138810722831290942546105108410248772105522915733268007878007005955739823213551019065513063009683213826759974902681959368172510586044121164510511057447299886845190982249211899344327946471302101580857262214998896167265897046974570495775642353235320510298076068938400285412351618909842336279381638074677194001091979808860418476015785953260895913666786259961361744740862479217058077505174553493199329419336822868423954303325929058317123172483560079906935071472497024540029594337349345184759904578483429909853113766745124798193711216222772189673463058500107688597917924821605944907628792521958906216051929714022350866946059871743929166885125131435149020319223997358635212620059648210735995885912051726702249532513008800782691110354938512833993382365443622737685495680529624414377270446384424417937964753569713159376818854089679811216094346896498155437318510101709995642796581122784908675236216944734222482731812790714146584571511330727020013004661680750398255731320227284079382208012784511557879451142816497280610054870007401399378003384973504578899875666566024501297797912774115859692047561316300445803323850283247994875128833669767338254191219999171719037988001031659290229726507587145008812674788)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1393946130340362911776555694666147618758670,330333928368535336339448102097318322192,356908102719792650477596649528077852689,1393964075891911190346240558510220363440146,1393964075891861654603106796516644278181907,319700104560735303974796433854143340566,30506011840787713978870835596468247,3723874771756197649870732566552,673062792117013084437997919175622921779759662640295649720181760026,329669314667782341738987463671104938014,18056808495307387241194575710586629101895873156984408815271094997168088840167601325442759653859359,2765985240045132896560959587817046922895392,37484250253796350409202512236355618,38482944045499195520188891558360456624796022797079278662695873305209496337237009340597844002903970902325735202852,980098297628140889409675995292554067189797,330333928368543799853347220787399434281,1043088257294461247367997769276910106628958950445043751616580879465155753951438134635284406320,6993497283263848989159922274462450219771198698144343347747536820544975609626243889475121324055677995946336423459012521628646959945882107550353170529,618761141087811324753757912147161992215356606988692671948820848745,25151445801897602743224432897269866,573443287033259053285425920410450541333853613254903442674465863601522581859963634544302069533273215213701,55636695267561569362055,24502210573399579331113700734214281,249915472631626238646421722429011304590,315253780981579327764073687243979173456572084633901368843792372921320641889803037841031767724715245698240318774812856,21156323113378593612130645163234733170329505933892976751435015241728572867450835891038664217606487704939127506228638694613251,21156323113378593612130645163234733170329505933892976751435015241728499307664874328373463016949184490098313806750773881708949,17082129797757317708528337229584598334818975907800879233382386894987718357295317931695575639999226447746212141650751141168125902709694975]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 154138192639408411560891091189819923357378870505445760226394092921267359253660612274318507439999257173339579968603696959813629308254966093610604999360321228088282766001660507465467036635181040707462979177803946562875605068965607815523616015613417639387210210878482717760780708219879562336954552371741527223239215527797275401038438798907489792485796885361836914853735938116319215867341964188357624659914726600879867567730120774251735008805585570134959927258555384315440662203064449606061133655197008993659950966301179202498988110514524600072060969296119265920323994562681647774354049928555870062545922440213060858396074156844214863543855302819744182558842953856954167819851781794554106071801173432311700516865203806619944077118044576863569790277124130634895396426570669878989383102149174284658373450043923918498654368688611474746016754421911086549780169855679947284908629186500944540218808197798566192803888557444907377496113113922338390102507444501250729182647024909303448172779294141051625029940591103846722722719272197431079456528149930053372650052434360527277570384726219601106854101599617724252806848151354584758883945605049133973832521196525794019153426140259066186639172316335625381429685578275720841827447807767604357122506787825943335473149146432550768602824496085763185228924120555330561201261506286178915208148426334673807160824995869760643493061092026853202376321400139325934751531989143052973835782009311518643237697928310110510978183961752295926726081562960530703691426425997248941539383858077816542720800910745057915442959373700548675070436015756511269496247808435064092566070203816270212281715007068342730952472861267787370387349398152848795870121754665057310180749501442282925918928423525042111459800556966431578976032655760680137917854515650876151605022864048324295307233514344132687713568339924963955709269300047822674581678978546381469908570967127836852238108844923993646587524427043409152162830232584775024479933309661997210350331996499199928826301851744894916298774665549621139415346901276649033352798518206568937283862580600607356812996929155090321655326077402276867924932847203036131387672438571767028384302797488221710064710525749961305999717672703755326287910101941267221438024501835853352883856560088956603061030182222817403273868596338330675398903406806267312796791651013841628125165540805354654209205795971728149165261822222205002441834373297038373805462533108000932055565905412421275589526939456663662027499645067115366098809415119017228615405084002729047483313932494265070829682962898337550504841523410474877368886665591418369759153850878757042440651435559731594309321073616505653945261709552777508786479869963210139125169833313093450076124316088305122583018877433587145722819002173410455262221741541063272922127400186020607117034828752583565894657848181371216493546772069787071931494833431409685482336080188933516294363009583637430221899376093405673288084048155472236940259225222690791248408877337724)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6866406204478059493411816266457483400781501574352394625579,13630809339458529109255876914553583,4763885865754938757151812821775,581529036347038422503891728,239228019850425929411489406826240637084286469401155605460600248105301400119538772515234577,4697647407376458164514209140002410834606982741069665150611089358021790980418226583966068940621183408639419154,2613538737392546213230721103362952837210901,239228019850425929411489406826240637099255169750572544123332165552220582426749375942763292,18056808495307387241194575489676811301722269565394534042985935096164923015645247315126479776916253,29202639141897696461363452981718827769077938159326069044709375176821223334141852394274,44542310907536638053854826501153571,1075205445966444514852840330182375593528643535077055026738633647299220709156979792099611175680996605960997,33103121026386701940972257842307879,30992779772591628508190619331175208,1350324848062409468033477879998450888614697,1393962082049917512972430608322272588210989,170159439768530438018859329498571186990,343615741612568149783125404800753410864,345588330622496736121295956613641338128826677867580134915590033944062770619187,319035490642062548138483509866661946164,319035490642062547105465872527131681589,1556434744136635724185207812540836829165028655985161268344714951060159838098895909623523550012,1568460177171815787977549467101376294105667460831454015,38483127576909986234511887242428361342174825167090479204188751277161873409369143301281810771723748019082518176576,1393964075891911190346240558510220363440969,829430722539922469194208327230760610751239308658583664681648333642,267787759967636201095299427116138935015152182516463883859639852984149794202449,1520698311068712980179616188992950027494140698762978154,329669314529125799799556358218620347246,38483127561227945283700401274899749557100402614842699525276543333956372101656113987102126364140918244081313883007,196739374185507006538154966090040583042,5350289552529531779,38483127561227945283700401274899749557100402614842699525276531357315249748522733612007580241547046498952408048618,38483127561227945283700401274899749557100402614842699525276531357315249748522733612007580241547046518746301703155,12588402430469472804735012542787189877090466283622475143625019841590739407477032031026189213828639597804667459595712948679945124317327564318993294335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1388223108560748969660053142527376572207809290370526262813186783653716447490099616469944189237747630125429722094481893812583882792914342017380777987426484424911564897983420477443725613904601667979079412104820177673146967443381728283016438269329703974562719418371099282498555216214901804967138242135685393166259299120986419658855900120936525673036564894141611948504333384130478753183605003291406905304730705254230186107690878227982949175018463230617279420117974213900298854201666625973467735710680870321346508549112977782651962419753717180916824419550727345724611247967492369612738614704091465542054357802126402130816839936655807807698331074255127206719655923790749174007221649962765460369984810778564021051889289129902435250291158157828253866296042906069365998012531236369872440141880096822076877472434921219280276165387192340412282437256198819571817640288923149752633787096271975598165901652377672004794665383183071868356899761536420085676026472426750607840210191149437219358854060764615231223796041820264987512901838501482813909166606737077802740553542636041114745111321957809314354290431082012552837624002311039655436551048771350732328757543048570626738123024968978059112417678885182238437293410814342743797879501781617639358804512041540135386186091708838378302739063137747380545657838739731120685127695822418993316713982265046418104855730835028420446606599929562877675966140768153615158140980681827702827491430469895884911303600375042593122069208701723235927824999474586486073604043563225973242782402200254956023820539173392388240495903631804345483678532012842013463108767865565688828626770435563008023566516141032123426319820278018416027501176457049214328948988340986345481869423229265893817599580644617041985715841967745535062820575477391569684136801511638857844429639013386713254311943566640874630970235698281194044889684575684063339518537046715547102573727750713910050135716473123515994624728187611658583903249709290592239393467571850497179395811862564522477270715748553912212188183562324290222275848044132014823009780780343074907443061339569730887586998892051195762952097108454113396602000410629472557126605446147189744940129427845664264098095601453819973776723734496793979841481633798410903630113294137421844247389446902517503121561878811070216578104138200516101149428004831201733450591742235113643771515230581559749518389137626386430177521423485637583040363227799635133554407099522448831166039050779439724634714899731019064405331324903906231361696874339691352338713108073355538592861580424256629804830179815420697938698812588916590451655370472000915342413943474313849106786884432493519993445097608516578389044522757428479380812132479972549385082135113278968787950179286210533499109450590220574501447772531555476874260161969947421015670871598916952380123128169866114502591147471816548791793177932302535762467153895206301393241071430402248334403357359389875627694733481805822390446707486524882914847084021333)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4697647407376458164514209140002410834606982741069665469394107831703521697817716505372019072454473449579062293,90987086018816226460527980110587824128218633348119,3114405128404546532645866776604649949871473470510310892569,29202639141897696461363452981522617453282515967808880646646796380976966360010538361885,147921375193558116279865962410659429084919771000554146441442455066461338186927694573417470096134644766,16054320649131534061187657037105641748122534923383166200486510523771572581611809663232919734854687,247185191632982515685975522794982415618897669221047913736459297407899022776465153159865376,2706095543142271645532162645778229170807853,334986226591498465050957731244659188782,25151356629111296328960445850100791,359576863383890665794647245082156147769,11419337376152924266270156413604830649492186209,4697647407376458164514209140002410834606982741069665150611086069330896553107231901693695273167312121707472068,74556833394981852755927689628841362590341569032883485575244435758552744957442102660857065527519938856691634906436,329669314608361218967845494937888499017,15822062327619760435636608608511313,1959755939100475018751124397616632636841311620284828684640341491525044419511588795283317204313,1393962082049917512972431202821625812624794,5003424393025470658928217201492845154580382724655632728320103577063903697065882046607534538789876921438671658471452157436,1238688213505494991937985756573215399213960992557990658653611549746209296848395274821579321071932025611775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2364164841016612378258914758947825017228015162338638690033485843081694318978694859821780362946789119089805547196498487521018188174887481612752296780027682234297375165103859850839520772867004166812431414577060490449284217767297978955511955658936635036227349230286978506475009857684293309900095130040665111189421538680727615677664549498455546150380183707971199166166406617401384615367514883723242462567672318332360062980414198477761752940723591907898220338904675343874336533403979873268904928550770740395042024747813126461975566798849940884146782750980917744484801725363137138630398075934076939499999679357116702265434017515459536010347952607458980590532810038041521652930284900450623564343153426941903099979534060752248627998954425571179471276604825634209381042644789024842970258660555663398565574574135620929104987085265948794818196759910172939065227935043873603491434511337738814900239838320541194184652097462113526449837808046703571160801152387524855994171599291325787727088465209334763337248015025611446756415920069999256960967138810564215258764513074194186674960027831319568569810544670229760732834230363121462805950277617949927271773344685788540468789317558096240083613301714863947201690436096886622043144512366315087661534790063218517156542344534426726193914044209071719404396264049876473130337070968001784064128790953383161922402484175649254161119178190035979544735386560234267292960267947412286139920238031982939264777243077172655926541534574301699640038460664318503857702509569392753462377829773236226499203065260820684825290576119131329009112111041555528547821239794518600632139664012608384137835504053919325328128641151908274922941794100765827361603126239285577871287542486426079940960330854899856868010031295715107309686664513661094389650683724365042751748802394664662909589579752293512025439095512887795224873912831281193413821212893269762579352386048357863723934645329455906035049756756553594395055621814529377141692642352811750061410817364392040918256188831429517922750424151118171247689474386043117163223955743433731687411784332568200372432472479962141256569862494695532278257217071446666095232118957836073648476595261991695330405083527078972302869567662007684732764396765812076373769180319745354818753740530187806989310897981089108133815413817638900906370922633913050724457619033271106579782326995717456036900470062178135086509117188767291976376948757145784160294710923714458864949315605449235960056696074653624273351840796389286082772771473855683049343798385679552942624892523492055965501830019188983013850731461332026635429193824698663003987596506995082785356029967749039240754037826327688518434190002929347747479217911753531556779771566242152311154609908850333618911029001617999916861070342997777513030381777210775054195997792913131278912442551950314898662206287019507766201028822361971575011089922410255972651317387195321378461453477)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [40891873363220027454017541120992886,573443287033259053285425920410450541333860197884480609205454842414950106102933981617672667894039246382714,113280025618960607486754689541027786006272898344571,113280025640742003581513784501853569486810844866176,5926750304832956034,253228319048569212391099698826210977412,1520698311068712980180021837176559842241511095655245446,30506011840787714231105397662066311,25152099430611567965185486810195593,305741587804228498985678428152462190220,305741587804228498985678500720229623437,1393965405119906975262113462257899497334417,337644682622688424011053043431396255378,1959755938614770742226577900470426213502624939696133516690664860953871170476453983235481282197,5062059176377820822,3238704762583901243756004987749057489825342585529505467776079437664844485531018903,231768171378400542448416058739260634496859083005378800448081021904792310048348344542570136,18256228808860533248146640434898585,1663917155695621229155599885978,117026458754899868384239958704916631136331647423595853476269740842951225714872279287197796639959000731,4991683760158820853958261909148,4991683760158766817360340493981,2613538739826554217584542337604206791239326,3723874771756395843438709024415,2990996126346934166977589487264,958680750053349383725022429865174034260370671477161535771854148006319463316326778260542608461792440067745,958680750053349383725022429865174034260370671477210587610552279288529053855003846762506603253037302654626,5504970121663204878765143486906299974884015521694489191544590439153234843478731054591297198277316407409616547,5504970121663204878765143486906299974884015521694489191517650944312402308785457455315037557455553818022487716,958680750053349383725022429865174034260370671477210587601783269464543636345781737766208905135101707396773,13631205486317057820704276201350822,20609424062054540505995096306525863,4697647407376391366027986381138468636750214681513939553313190998314373355269628054012204562747474505097127592,573440552602730302721674779830088211579613896539091689204068262170442914251007388089957988478327278020266,36997412993723310739584511581103787,70000534748372843463723160928666339538351120225007731129823974079131884190827407977736013076654204589,13827986616372867904340295091695102551642646190,137394981895721247422439629814242344063961105966767,2582561437929864332327475283935409512115238917107133879265101380010272061522006828708318215099951614689442466789568554672,41216391921714452282856835336808113,329669314529093158359182481291117635251,2765985240045113087101298664775282918336180,329669314529093158359182481291117635253,34888101785839177720065506010408633,337644682622694468640151116577269786301,196739374175572055333279691436420507327,184170616413049099545088755405421947191508972119746,329669314647975301553143173269268473539,48555884118913399334596,502414062094894860046000358239518359567434846529325893645292573902282161052792632542590882471296730346620322002249421,5504970121663204878765143486906299974884015521694489191544590439153234843478325386592184274172516012379973326,30173973588010560996823183934934376906603719387334950407272702585846418502613142611663,6794696479047044867638954616674390923274152415321896413552255355004627,329669314529125799799033938462285244116,1959755938614689216453350492374406893488842394337500456273735521855296291602960922518552585942,127329380913606890859923123781763037219721913115463783798940778282920580205261541052262105,460610477334201814514509532,22717170344465528053488329662047965,41944884751251921740431847244146398,329669314529125803341727607507075475168,70000067436014631975145815329222900913800214237500480881114673043911620090834687812085432616076453601,24016680694064608432169979329390306,3723878398533908756912188172003,329669314608361220000863154269530367716,337644682622684794872194741343249409765,346284257699108444012651162648282474215,330333928368538963116096150702056482539,42918252224787425285959805000918764,330333928368537754929011064924026185455,3783298311493643231909436434160,61388733816034139914685613380726497188075050084083,33103121025180727762604988337792756,1484744640039488741471854957520386981009779830059411189,27909794084459067988513205472995062,319035490404372013900430986895120410360,24502240283960079206180949076453114,1524593279581448045925630017668025147467518,9101175951535637037496377876834662635997670127452264502672726044834438758842827983089299637786642716033132287,37971087498152026168061886800209665,2613538739826554217585575373286733035611906,573443287033259053285425920410451314558617167116634524976949665558197870755074515982469328817811345221397,74556833394979938611170327567029556314092913684088950805894971762572680832151669828874096727193410343645690832662,38483127561227945283700401274899749557099960727820395944539998213350521452916042220812673380256569716949366449943,4697647407376791920642683869941904190317646039503783499017971367735191026165010673351799079855605143859996440,265863855385792035113829421309820938011,4035080688291776250665137779941950032388537064174496317995542519878047335545155143377024707245468162748081128813715629852,30173973588010560996823183935130587222399141578846822380318158436394871785727663286054,2471980609437769649104817909334055363651391,247185191632988849391085360088593095139296255113842029793960631237083336464951275162183491,2814859607020515796908202152946818590287684,33103021963376936535383138090886981,33103358707247467275141150144636742,1679319468273115196167233374461758733248016161088087880,4697647407376458164514209140002410834606928799782763176823730250251655631494728909839614170631266662969616201,1571438716438260393941538979906149362870224177913243467,1287202962679106736687343027381430348498241142351472461,4991683760158820860555331118926,43242790587904332164017820275025743,3683346385255195434182517570182419055981899333956237892690870802429369756995299153,1898644859689031055567900172074315777192455463839284837021102987612926255178352357092106970962,1197372493953162497846776390133162770485986347610285907,25151326933057020611383620033783636,319035490404372014933574755810274191189,2613538739664294939547141042375346497791830,4040908327973623587412741138265,3774603182291914973978542657010397359942525136950306596416919833782106,23690844888787910139488164185745243,70000401249177130528006093800103825846417677399217346218685545421512669078168821532330396220081153884,319035490404365970009328777488805930848,271179956122074828025501146494210713441,33103031893494947573991031412762467,103082735376255049257239835834687732613305740878316020425483175259866782701654841353685692088183793513,21410109336720225435848343029376591992621901674,369546153927247477845391477975114852203,266530741132420483976622960356780025710,2613538739826554222420245616062723490064239,25150831705056463090072495699208048,196739374185465904093413836410226583411,266530984570859374440065363203861784437,11476691581294473107470074614237822658233031033631688370039,484816298871379403258832770,319035490404374432490066079889270777732,1043087262647988425984909884011934941117120052903364098597612217031206181740488885110004885390,337644682622684794872194741341100091279,24345966911333373784064798214660030502471921061690403816562721207178158930112037791640,146526958512466277698595767128704057051316367140763,193301478128607262832559742549337760971926888621985,146526958349122765802892678019335405074156540667811,898207641947799069696158909816560139925315032998154497453905624031523499112868993213181303272725914593224,60277694469313210028176108805327194766161786343382594037403887344556692055105836566310029409576191698039900055527,24345966896858037426696884404598067453810334124114058354450204882031833083240522459135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1559859835281450456269770336994903594703366191113464106786617998873937342052222496613448740089902018898778094445091667442384906334707715749225472542553706486630610660268899572718437774680938677035282120191050888521145650389703153432502075230101458959214706676446675269198014736139827035147629175030622005052984249090102742936883341838094403061345340092176932612136024995131364714681479524827643278905416748157225293677327002761634194371455837834219993929444222209637443968330443485635330047998853818363515109564466700848537018304831756514346467458198888570383606584882378328892842209126883878850032791946521417178529984224816823241047908307306238895475270171100760864237700487813453942749964447640961560777097457134157423608447649567643645945618905925965386414279955034871703754755304026617614731432640072611176069287621991234903628120145087143398716119610346720704733158744293157828617400030225038459467357900746011656028043204123218264504783712338460043458393963056227725442144687160570849405509168266083744240643711948645609136784379386120342754613898698316867874659173425037636352760145751589708930423902570307129504993839236316462447038045489094957323547111672065995100756409180231124128792754614293442948459658482535423961391853551749558838259405496351575283131036459118612036168653436925669129489960325576181602797102240656556047843565745011677382562329705179135645500638730368508930453335351633625132235079156071333330394529454969818801664176012606425259940158352642365478988550191268950516048066381814707030325525507683636210676902255052806846450344990218014877756292168221356005139041721658010109386845493409046705590826861175794616780578766609226066113570864647640101664236080317415567951483957628316626766462842771477122965446540664105318845043927659061942654397789966257134158671593862024146956326194288322987558566231300866176239540837741956727740115154516512983298126113321891504358485699166321244931317641162317874257541572636029053034016621600230931934222469007678222879523513632413569409239961138667676094269510465966417172238417106775599871678715068907739670924053745360919551477267109940521338328397421870173174688089219206052794243583938865901873737291711242486812969243233277221096817083308653721383613474311708792798998179063469395752686077844683169378754565565703166555588667812435737618103177109281146562744848168164690383583647622130684793852367683325685131644866474949248737439481766479969212065270776790226370788024622509418885438037749174030504804494809542619298456813886366804498337963241796748401959661346651078185586499161053097409164653058729179282867613063733514619071898868008817804655930862593412625418591210717703130896352491697237502697409103613182653855116913165219971297034690096527609932817054215465372642911031359410985011219756204793287547901035709456268374192154545473007121881591688930161951203733024229437039008842348176150851223456711866212281225449266955452659392538303923963797069516040322409522480493440363697943672544480072316102229931852085931085615714024307913351990076066878724685414535800905121924755683003219485463790687935843589124480293596305834683107105670811544282069274882004783265969309504502822940698039332436414547292538172609028776086305249302711109290924198434104625583427391798485586438277993872105255370511001108086575850908912501763762434909898375615191184817098799245618058715606744843164549)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [40891873363221060705883847011903590,2744207168237624761217764014469514822461543,2744207168237624761219092180042821910177897,329669314608361220000863154269530368106,319035490404372015081148708399950604414,266530984570859374440065363188558604427,186107578301690618429450814590212647055,2613538739826554213957764878760319267121353,303082807343622610384559376013069658367,231768171348757767603663127520367478225489357989664327389831582355313959244541353492228430,2773090875319465704250602137937,40891873363220322277606366524385643,25151356602514485575567637347543404,109644487550604085151863081128142853924881135506407920024550087284167731080605799011222695558548400503,2613538739339776385887976427814843585669496,7853512704437038151475383745455505688660956540740906638984006362424968245346710622016154651066320098229856634,33055824878095353487809428543569865211723178304249878721511695382002074738535626355166940116680516115987446466013834770491773,305741587804228498985678439147578468734,271182714559489067744014808046790355328,22716942551407270459940383580465539,16554942615649701201107006881723608155167938562787699419071833766901565775131373438905523336489350,265862475865004573717499145939866626439,186107578707762758084808371896670890377,265863855385792035113829408083469117834,40891873363221060489695663143823756,265862475865002155865751830288581273997,25151356602513600131871896405059986,249905248999747462533502454780260034963,2613538737392615551171547930363428196067732,573443287033299795000327620842517601357134526306614196657466806491292885124758211279016679031053618358677,502414062094894861960011636785179242223111856954850762310332235841664979766651761683090765173281801169723929462843801,157129267905164396568279178147147259322769961658778,2582561437929864332327201877594811635624692354328744176594432233831410409967453607382516970975051692699039527642440673691,2773073947848801544459461994909,1400899021321301292185861663268264329812753210862217630,12775720944312940629819555248407434865967833178927913871776,573440552602730302721614034371022399216379288697983313280379246328681799723457965882551352172244405594530,573444107586085859280252136793765059619646326677111774978603405864673901200495226197713468599274714540519,22660301328875675284819684631118672400729811435,2773090872810276149267370617325,94017057897916922340861984446407310890259635453650223990090225,64335976074748216637055556711225922582462274527698922127761454169725249148704931991427128946951852193917297601010,1227511362301853795036017057649266161817293452173531661542837580719228207918499784862487130380843025443315,149015000604851417778187803776511843604623759219135817527317303353243939333835948220074667072329099764,671993423121380782853069719565348817261136080583846808299554209411849543535640894626110369396901948795382,131250664790825746441997110617965770694414494027960817596796368249119907205111299791922039287865420279,364892720602487060701889076130604984825,56226864900163552520698,366235586137420311943367200083654643966766950816045531547815328706487897778616969598126278199785528855842050678422682307911592444,5084119701264729680482619010334789087451519625507707987700950782392668472806912999617353056517242082992175747846946007549,74556833394979938744669517312086436465592347078490320629406320582378545536713444589676447008469479791768939637246,364229241944110231762567513832650746367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7766496558117836459430525218150283020494651867599822403345088408753690152420029636958310562821002024606426178991589640560513819637840752350736806682229423044643435681247588006410714852061784734210992660854319048861110901053276984264441032755563798074629451009494100241308164801588392328079951793277304081474888106508882617918424075931760873911973618658848493188756713160654194266141621649935291110190756261566798334785767508098467544532244740661477228677670585898386200337828969883100681121082234959665318560627535393717129727421616961968882103130111353488427136282545188115143492538567669633452403755982449463419394387140941260671878667187664257889534360081268681570384000016398871717360682389754345528521503683379129587149698096526427449482159766862126805303264893755889025137736020668909235624228245952633060876543310975772384727026270892083859361659085748532572303240720507168349500761259061525461287759942598991740003036310908964225765950967765407034864569276502835716219353333677148581480300292653905798117160729477501971378391245416405805420233616437374838612215089767727009355770364593278315797125125609596793056989304943344305070598712672857631686946268506238512648608246913069825775672676873251323860343740986606743208614023915387438493480161170304873743297801385607412628584116794429191910591302276988763166983491071689104587785624767844254916531329407166618814124390500871279646364625062221393029534395489465555431386145203975933582993927697573556252698982294168998902387118359449512908453824649650822051976366536393939978237932373337339670710434810534405130277378776165253178337705786793332357010722784279332500009745067921370507783159188263765681530937369017673926066186636142645204487611219538747194283928558824472751546273932031380658805699766818838508927900993491329599206902153845885411278469345905895711900032349812320749292969945820754714732265070333697074384569543579555184599323955392345909900797718653413168255507347006376401847141928376506719439290100311011959730696794248307685455849756591831546176339284723825236130347409165929782327197956282681756510110989594119532765236285652382251353110792568647032428274077002388718396441424676752504882454640253364494661698660507666334501423707822553873608658821326951879494712945911532812666668149464037436663031123540293106707858984971930001056512076258681119997400265058931913172413534616064696728098690735568336512850136505133603390644826729732004713613547065513637710524727544491994517292000391979458164576902292704201623713682185201928275952520600732631921032263667226841718180983081699138485908847224985646137407142461052236818831229293691433162537170167645369221617117837686671372912158607819448960912584274859930801354276430831907864716874254869327676616225804767079703087643724616251234352607274530974953953860748617138896093146194995797374645312218835871725603265832714969771033831130985672795417198816022354137648328108214614551278691710386499731260150882155565947423808599140769108668156729270520252826456153896024982167319982974559683271966794115317216982984417698321082287514117920226644885192316001416421276)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [41649108592760665597577739419103912796024469945983441023657744213473949176407957214331380612033644509024281809619023703419392,303081428020921272637296047203901778433,591068576073478416129469310054059810559906056402039241403338536827741128094179061488586331761802016828706488120879659,4697647407376858670237556398381979034745963849528508597606892930111876799257327287334794915292241030895741540,6863499027326020198,766329989401294343021659349215047027161676451330665063,3723877189607530601369071561320,3070169885723486248368960383594,2991016684284153768426137397868,2613538737392605644024455936192199462496878,196739374175572056661589379931584080495,265862476033365629904483775228179655280,173312598944797438870574245177218700438494055947330124751319555297477288992151188375667521876427136919114392717780991909562526322,16021809666848846001220350417191701594844306872500108956872542478537776705186802890984271437638259,2700651025433954389870162534821121849043575,914763418078921338221992896317231580031608,74556833394979938611170327567029556315903490442893313466737287935087747415023344100787714147179445415333809203836,591068576073478416129469310054059810559906056402039241404343118304689535558610125131823902437847772698080283019291265,329669314647975300668077830469458602680,265862476033365626952860601650042645177,8807608128688907863638837785334286251066607497916803384289772595296733398385613660615309005341681415360719546,201928777119691932354182558505704444822008165519204987615263387451722652893551471027038909,1484744640039488751443661559616273724681051851741440702,329669314667796849734752950116085672639,529502941391612042360283301746954710255316097180778125048787471035065609825792852477343099231098510358437090784553664,573443834179745261403761590230986669916975657530932913327048852643348099956370326275723065660127586659010,4697647407376858670237556398381980845322722642370025675850467528200834742889527031335649710907865049543584451,74556833394979938611170327567029556314092913684100471949659044360489658457079711901043713292383829791315161361092,6794696479047044867642242995380163527702581438285069921962909352536779,16772033388522971013154644739885347601294043853,628007956882609442942447357879336371187184811128479320514037659971041835526297221120234716342096600208642023964650190,196739374353869270913323656240740641488,74556833394979938444288186273620717007848273761345485926326102225993362509244232352118168340657455054018995923665,291385510284761877420714706,8807608125954310412006260916465357811441747148848695186474098510968356772718101366151574997745651103891466963,2582558973801097853044112031810682902223226647386173729115863293226885685787749671429541770140352592490131033735743777492,2582558973801097853044112031810682902223226647386173729115863293226921603651988715699659543898801427861622097933919955669,2582558973801097853044112098580649627213288350519151174373005363198556343000888220787791704685498511302076634415017077463,315253780981579327764173832008140002712796221604757527064539063584075411649150936742798413263804781084164771677317848,38483127561227945283700401274899808858029722931900931877426317856908072853349696272875062313711751647039227800281,2582558973801097853044112098580649627213288347805274082873407032958611381859765380476776439084547791627289509229553101530,2582558975003808531751255774065150850503726398599590785166979010614925271952245615482946964963032030080590234535287958235,315253780981579327764173832008140002712796221604757527064539063590061722355658315095760706338610676332675471373347548,315253780981579327764173832008140002712793507727666035694133540924617925763576966435233542729179331284758290210335453,2582558975003808531751255774065150850503726398599590717763820329164806068062204637173780104461554190931521628029354879710,4697647407376458164514209140002410835159176368706245094362804219664083659660175440020022254974038550717246175,315253780981579327764173832008140002712793507727666035694133540921624770410323277258752396191776383660502940362320608,315253780981579327764073687243978748431055666413085967512398709053103544045485715676928728182267943558319875593186017,315253781128394596161041952382859703336813792063247214864537841398564668610648584740282045986340676715313033172331234,315253780981579327764173832008140002712796221604757527064539137152840839271577205472899156090854437656408686034266851,1419776811216977807272630036491088542242701697181718403878431152452972355963738873585929111959771312061429637858504448409530743761636,2582558973801097853043838625470085025732680084607783959042035465597904830343155471794573665513974831350659488082682817253,38483127579149730976689691452985803622743269391270839406166960397320303542378892343359990418050385793492132670182,4697647407376458164514209140002410835159176368706245094404708394609635308130911491543663521713613448589454055,38483127561227945283708551905603483702729235268206668725811344124967729227861333453144286430945741993218008001256,2582558973801097853044112098580649627213288350519151174379587783358550572167503054837706866376305899137673326754145610473,2582558975003808531751255774065150850503770878141378297797482651928214769758208983171248859814267840669651944273036290795,316836856808070898672873793072975960208529441697731000404098322151973520830241514750322113907947276508525163087664337070866934508,7339769011720831567457348479001049232948224344627197579273563934533701334780067654348210783468789356185529071,40242836246227191659959081292311281,2582558973801097853043291645902677886279534216275754530948148045055300852516285104977358717233892995594011523469969304307,1508689882865561834958048469902894963413823627053705974,5084119701264729687204314060815722906119021623488980741260184872836444455983646360350208737525893557359542779787272628983,173312598944797438870574245177218733882554694782252968038306366257800535583711299513781718758023556054805444593689747347740928760,265862476112593792418874213611289979641,1536670218563644966171312712960903951620015867704830684609322603948570898141649146158835256442113314262500960187303258126474135580089135172528895,74556833394979938744669517312086436465592347078490320629406320582378545536713444589676447008469479791768939637504,1305129008781583732164812223423750692550805102818700035,41649108592760665542513614932662596279469751478208238446037089663960090360891725167136557459069387666835408637536562762066692,30506011840787271275027462660729605,2582558973801097853043291645902673906661511153424723225177447183837708403611708491223880692838118886776528829566955924230,173312598944801133259832242975060087850161285637942406099260356238845425815529068025372972250319183985912983399112731575535643399,173312598944801133259832242975060087850161285637942406099260356238845425815529067659997562917593454434991775220041976661552507656,95279699800250470414016433969839698490691355517319139035713973347231075675450387437709272397356373128624378841339783811693368123148877277966,187570909938670256374739698221172558620050224117931122076945611864662866789041066184781539991281724013872920933669032336898125992564866788116,11630811637489978130381850719148499777006090393572812244263169913866816210921925517781771204707918005276887282185866079175269474606623509,2548198542959237845026456313839228256135958,303082807254490927556011996236975713047,303082807244587407241656773280994175769,303082807244587407241656773281531046682,1376997623187579777367508482604147636084280316687559488,70000401249177130528006093800103825846417677399217346218685545421512669078166402204681425087325383502,3723874771756197647671709313872,272036794086793789861014353,4697647407376458164514209140002410836263455795713878524947618015976076056309912181192371985424599099042278226,7258737035564708365724071947617313372289247499261411863452,591068576073478416129469314129126713265947912129762089536744057500657590408663111835372143583242046232219098728737693,629250242058944633129985527016823469232726343453923714841947516875371126383419617336333218129418640159170010852469678,45516262685145087701931323194092464,1144612645988193457966683235037229663802434641640441184138853533673450974459188231299404982670437296221122,42227774657535067795902854226261315707255645693342117391674741159023958907285456701776501827637223472570533001245427178253264,345927946776174021475587142387623140089419190228025934162017367456039468068710088575983681788807691420520561322526128679900261366,345931252358643854206361480986933122794313826684447112162283521051488192949551585831840433397152415203544401760841073025423092735]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4272587113474659023790669206563164644479800897787951619553167639904417089732531351116218779313284347616474861491362269288169706378452248309072136757683481061563496449992384671546281596475735642614471759315938660570715241404162785238786584205334105422273934979364825025761209519342827826802677696830671203737620835322280771502765902894328782195638524313014151052308521581502598994099327796125838645552313199476188160854092807178524250616616222816481192703499581381326524293296148576901554955468397197990703731133913836479298849539614391582407858950474825443688903248433133338169042433452092064405122324428231264910043705013791428216563292599838312571043143129727779152377848767515969856089848381538875065160197282072441771214418238700548904985927314980778500479538068819546984799503588687479417989348031544916281558278197504339706670082840407579068178636998387444632143825442680312425025843607825119268325524403957564123460282242521429556976973783317260384030295655966227553417440690322163187767427058596033931516018887237337066910747418318281144244809506234023245274739002959555326379579784532576240516536298103886491705207764287977139310909573354793148268057068018893847892814771498566016852658085572123359900583716671833223705029092242095983582085790515077414577166937012434083028040486592765207927997085133209777564923791727297364019582963726444351246665017457366003461983370733353117739264227497754150606009968044238413679844195680451792229905972484858212079056972827695269327145527131623996510454458351875258212638924066530097495799285421587319746868032655238465614235607463529515631099357950868570748081246695879233220554868068819689283740706658454308663420071132696056025422896766362083262165843568883087131313137619789458743763677837401295431103448865391302635614086028647889526383397534870505355243826328888328248608756141240626458699618444987211320130482139663763202512622207848119459393309639001178024163152055024854173459819081242301535896861747872036977918420621500795479983369944963070860769535619735568740308230790905707915649119420905583948531033194150179493734933790914979381207431897099109249022334204887671893208936320587865757689569411998804191345372215396667179652624298396216520946897623411626712343976432740460322700729825255549870845520973291548196675131456874690235509123387938466632444241720981097626990572042491331392124843945536843603069688836998540226688504643904118331100122061772194827877323175228787765966984138622750565820992293022586380981626009608717062830533279546830402251393265556995452555097672189530691936052717691672648370987400101736385482755564129806047170883434811049005561266408046471536707666383030986100231307747243598314029892004980440373694902593349276987604120785903056951497479365743844109814565376121650861193428342474408206127345511918047894038365344862601132215501620128614308086949791730224004760875335785799594861804233681961966206714380612272706616926381232357442585176941307308805183053762425515678561524598285344854083327315399501373354261616733612745550203553029685346963936896963418624723759795337209377132593348450808396140852882787238845687817502488199396287591964085859493808354066227088012507070982219679609558957570047838614827302530474512749459366179731735794258773774341367800570814572446)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [204705979683845557170139330348629765135,315253780981579327764140457210703738492758799390598627812748396331899899656127892570638484155395353824081362590739553,2177945404638886901153844284691272360799330,270789681139599204724316640815386319416850119939888416103408536389899753004347902248006413093359115591599856803974270289004571817,76811434274442818343062087646538480554128929008297473002205101558664015548070344461119037658329305892086110858429,4697647407376458164519182675930767860394722333214731382866451168841129974608617639765754322757363852667628734,4697647407376458164519182675930766049817963528852874598074642911607403045721080552957910989338675148639808703,38483127574670241892839806379736419714810818601881534232504758860795021085152981601199614368009876413800809344192,4697647407376858670237557005503064039044695653770191020051226364840298445447887603336560739460361439477345473,573443287100065686160666736806052177240440304913237124729358149957316296490343060709162191028963070028994,4697651889600539988052490187988638401595771173185061274590706601247072475150093689505271016328086554312551619,4697651889600473214013185943534730521946105113768942007456762231856776622466163852886264774150857862546566340,573443287033291646856422282898172527574380888793969990784988759661463612560506441702920013800271304043717,38483127561231226226586066989081100607854146997898171488210829664536660032133943818944843095451414142411878804678,4697647407376858702831127394744466756732204365282904415024853240947300591819735799198723463349291630488300743,4697647407376858686534839584068578066584638858007879126613106091619810586730612204363673065242597981021121736,591068576073478416129469314129126713265947912129762089537748638977605997873094175478609714259287802101592893627149513,4337688095880085875653180185066036143156829036486919043215047529868689944769739854237281338523642230905201714968741915850,4014906861119222304185935030743463869423058092950937224860943881780755641382962817981243335986274625536238213602404838603,591068576073496337915162291194602142916895754400164641942161253679761692916913803531769436891052755519936055140789452,74556833394979938611170327567029556315903490442893313466737287935087747415023344100787714147179445415333809204429,41649108592760665597577740786202402046927025139621731116056139580787419598145213305702212370800117341639186218531755101629646,591068576073478416129469314128131763243703234864095757367418931605071489128390535485090023935241420157893028366888144,5144641182782336556584528755719005049096749999801552573703766439575280653096274825658070368431661802917547696856638794961,628007956882609442942447357874860158510071627367914033879859399994521252451021530719935313849537507296175808594422994,173312598944812214923731530768653335595229411931085144995559448392932044736727285036427557458484108318250039823538431645286771923,9101175951535637049718593734841579153608344257908533468981537503446971435931668224863536538754778995552791764,72151925790219533218929358142508450724060382956602283999319215482596902014890020963000977264986887655006522158293,74556833399462162459337685250424249327535612937659474917739701362550300069860596593164547269500248566908290444502,315253780981590527034997775401872270503403650806583839241488731325781671545780705662422866165092526934357834358435031,6794327860114206354169313130309018978523892681173414525277418484182243,30659640811066993264553049411640256633264321097097985287585655688281144573914444737768,30659640811066993264553049411836466949059743288609857260631111538829597857028965412074,2986041675318969636117420616315726458442094085837071802644777983561867908249675313038408968618574914813641070907446373613,945174485011750083343792945495247991957713694578509121827528563857135720993421981499470811307526028192851219235659977689732733851170919772433657,780530556389898970324597854467780754350628202718904264981280619854177947338135811780951026637533868872747660952734791845244944244292580630703362,41649108592760665542513614932662592204402848772166382718314241530554569687975262852652507112283575845395379234023952154209539,239228019850425929411489406824633404800883632874996392714672441264720282644949697640803588,44645795060772398453887761392911720627192133066018050347424974836442070337554153760461845065120294047869852298501,1393956765705792314933928418339436405992711,1897355629706364105291194777809203609260359823596865893069892933318297151062158600,4035080688291923065933534748207088913343502115087724986012769782362564770244123305722242715484538026110123477177601207563,364507040444210160658864821327603327446544688212533179033786374955496544703520261015577337001086155901553106242088204,303088080671084356676075085957385432333,24502240283960522180240297238441230,5449926154879710226058088699294789156794832258308623234155410633240874222312934186418588541627574737055100335,251166266679961092815357776809888700905756733624237914748477357432022450571283107362123195,2814900155290158374912647394560452309626300,9101453681251032572851366284813439723221058859967099507175830423980176169780605217624292658060764580883312064,5120225189804528710849088695746,203161975625600863870652937850534462310150848392646,24132150539228113714670688767141334780863065549,44645795056294549874851429805665312893578566893617884545850624576077785772676288371834029300530697291446046174681,5449926154879443170640595873158169021873972267877090461124327086177898344125390175101947892361643034933308893,5449926154879443170640595873158169022647197031430952584540456732309117234240046011438604842299331579222273502,2996128588905393438065528117347977709742697005165129246201950684855817408447359021259900552078492697992607424009577016805,33455241410409863983421393870037678574441652576115762662036569863810331538986017176764074986776681585438367900149992213608485481343375736191613364443369852337762790695040560639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 518878723876132576396998269041036179827181932273134355039567301292620669121580958942304265408546397213741195541050976904028580982978050021552527980783656161243480667415593125903415262244354212330741499808643196620741207313085248540866324676259134908976007866406057864209371616671628135266313691429021730834830960443724301668990110374767031997108403039481651333526207669617937067762677784015937415273042363048547733523836842569177005672132922472078235807811183653153122430540375873855448482280288916311841990626039567442214823796943537821235725741229735728631759114512592746451584888676539636038397480224888324162113304769945458006110481677981470564515103079876328121476234261177461782282252384415702595869456480401360992789578168314663191198333322054052973643840381624559195831969467766793985545223120368524723470655671078998315817374584602300909281909051999319979223457339689073624011170507106339063550453436978432866574552082143208632461007527324255618857785645035621073897050533361942337680957993576818880974829765729670825206606192097940826485732890656314319862548060217614066520250210548742263254962908616924587066842109968049597782566824819565936983483782428462055467469862278291709964281548930658497528281940029894416650221878952572227144238810147058586241211844842853676470662130332015325573864659616425045030446305229967582992406730346901869341718723850418855346937145919031171520486351638326507501916096018975540458548323276272446287454845491012096040870372801117546542434072254847332702726248771058745432564308245943847571624704661683535375447881203856049895786720378901170868987680820469894068232240545439534711479848446237712475286958059566727711370425352340454718099775729772456747447729282076114961034910950355570638165570532308715869201061971980900641213174066021094752439059420014738349968883595661255614065004573984972550367295345995527439514735566927453563114996019282538644133275592463665697825092313288272246919088896212354604931016844280193564050455403662940307212853831427079076452597014372634463512277409096776107464300076743425497234415351814677628494978320320693117715621907219263555134328886983121567792098960058614637698645146710525340456611096788359951987059174712605313731316092450717598635493505519491906897090786577164524138098038601389315097068425468705940134438351462983574081882912757696697100436490169440827356367584285475394031274045415828945950932082278202124383943250790854441300848069969195719875604663062814260005825944611906384553699648542123039908135176993490874751015293524094756472126902891096950777894166503178212984140703643499205720863862143775784574450439244124004250858708810926897394290108600063501764714608875598786366763101001618941778003665948934119504388608460191254884614069403409471130997102573441523811903896795276466948544998374930817363351956655770262812009733519316529579148098721175539875480374351368446509105136548315409801260558878546560934453877827851927106433424295690875626245357178859700109834283760667617193787486752320737835386669408)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [41731740588858243906692697931667252538795258900470771118517828207060064119155688533674789171268273242306654462947964965989982,665274188828065182772640516842598220643295758614349266006498943349166369215177331711114655663049471536866,43830779060387456331492,43242790587904332218061015803473637,665274188828089627204356530675633441991556671152281883627222934584174002900569584286711815703523672305399,16855315787602300367602207955847615988974786412434810242337062051788974511110042046235607514492666,16855315787602300367602207955847615988974786412434810242337060722560978726194169142428547234148093,17842213330187133333855239553065941255710060287,12383761323326509145981638241215526060431379279300268666630,206045998505900508781646876635667574537,665274188828057027666088393069926359112366123808692504346664197139622872958837211203790950571409779306277,33055794568101335194218561165755903321368921969458541540232594135652115898683655444012383295354734645092835115431333518749497,131523870027076435256053113083119003791051517970298153467474498044904815059139753337464290356801056570,365738353137847488134248541330732815377953430064735260447679565760120140254519265691930119015325560151588055044698020,365738353137847488134248541330732815377953430064735247280830867521327313760952587168940936714835212152122926753230798,1959755938614741099451181007816654534423678249090706232129750909847659525861457050102760222682,365738353137847489501347042806338026974709520311849688538400496826187734755321016011920368040139201038435696852971488,39666354256003821183737714246016843752927857172355963468224652282931082205494500532719677708873467164405412358046288445550588,12775810753225721778016468181004125254605479023379277262847]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 385976723805663782244575414018151030140981566791112953026371337752133361360495112019835711979802754918606304538489988593361408603762838554370728358435530555991013797765628777457841729991078854245223828964802797056322411849705091508635814013880275377019668101462524157632571686172306063402307086859172876966713486037284271171574735658903006968007098740587419822015364518819376696075326930414852476543816748997792640690524219104035913344068280002073799256753801258303811559897618012611672104584085251687031095829461713751236284758564898804051147236417890087315721552994839388471396846063605838412317844571914879630204028147364735609211021500691686715558549430686356222970640630526935438403627956009505960310415469788780836929566428184584094005531198163669108747696082971482222683495940749202228615908230548160479617879220268844855912493901415256575964129591375682446891175705289367403344996364764443574570210072014944862946900776581167972424606834142052903803441637387496042849751009333811551484405639621103178780666473155515499374158171865800714984542900094096777660792632919094709202852918641671655394138681623813973264945435228957004426661271087389527913579375515189477974434013753813857393314487237752036427629553475151100931114696000725758823716344896644002153016687051625501471073244317761532615626224883714226522766544194350117153698925437748614129759964696005319044625355660402325963335267043122785844163686453355132193305816107911695296679731209825596834023465521229315760453404836173992077591067202347687946212001591668836365035260783248687366687797737442775202024901694444688205709648838694857052285121870561378235081718841116552726557523511397311212291702170211886842461316169065217617311419827577403048624179374729368699175212658619015243613048653815931189667522578883694632298616020785247077548277212850954181859123275425703004051583028643758010672322533253416651270689871806679342177279683480865784980292668608150763337226101163770653247433944549061313312499931009781879631011998825864362614914494084909399946910917026018845146039099029594972750454079522912614175991820493918968579497648515815456749324442129218358083037760602194845567850547895579214596088881369441842803893808464123713793551299054987451710123319964998572383759836029020869969470806440615542777590663752201036396752215018240257800193778338357812894188361431500999908574451110097753854791029052460151816030947605288412173993561342541784127875648400094697749737790489183018694900493989078225287827612605488654479845392254305302270186519657309680150957242050854115969082558037126424817183705133857209610028696613812660105433373432505584586483975998794798098224298454316848671069748251184568446427251265704765512495252134698842880917027864283349831100082681777830713988864918479360625676833102572456600349199745910809533715332812426115106714980300688909208316448269)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [29202639141897696461363452981718827769077938159320752619692252231525419643125059039382,665274188828057027666088363422628054427975130356090129212977440856173696136682546010489322456618845188279,131516994757689008838287191586661994322129050541026886049373631246006015115613356145987441583901389087,2582558973801189597470701842862103369578963353830499697642735656305368910511702395453973737470519257241184755836508025120,665274188828057030152826051210173367462101887780317499228818922428034367689204122147480129203424358150528,665274188828057027666088363422628165017704334192745902608470322437173961343364123117488367469564323279295,16054907322953538340467848443449738355347855333672944115283896395462020205202350934464527319183823,82523842114496830884781638962998973783429984701700410197388184264317362662415058837029483390964576673753567703509,5449926154879443170640595873158169021873972267877090338506724884787267540398741123851586591297366531982340580,365738353137847488134248541330732815377953430064735260444867227978334864928765916937165281330076124109893695613022711,31538257165398975914894142562201310056134669205685953477900450363724893399193079535601595396638674856056176251821780151683614811038226078919579634069063784364335723229225267711]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3600537055934462242225695966460670425210195332981697785143201640883910113240494093700729453808279795510360149265967086006023050992216067297431374933966152553457521047578347798889103469605194869506266390772088303787242416647526923648470859211746304574972729278191335807142221104862930757671088737761009621218000027856554650172191673264531005596940107128287511086921954159971492603594901742566661380304336578434750141041347263666322479002614985306122051420781270477138450586507099548662010081670623725091685670435678110152118385956469615730260256485406695418578001438623339649304881261105117039304567769548117652365193834754967269552470856519714707201702979844781994699204105750147248336867965892929068008781944436187808576575600519564629885829702079218310317379450262073715890632294189401224441570159322175346631322251965670327581950321132859159153236136466009459517871846798452555764613959310577862502374000121621303446381369798853760118808996690448971354716614199645412227807187943556547997320054127930337937739305696715402771350845744925200819680745881195431926248005186422988352095852042448505779059006723811031215956474221217429379974342767584219704784441614705638930473385075091520813255501899164065674118604572666534638967635705706336910878968464080171217249265897052757811089808447333863644806229373306816766209246867187392211883669444120765036482508784662498202739421334637794730328066533655307071460455672190145226500668341538501477601433217220801254198204733755662806904707215407991210360717898172798261428794039653593395131375590921513468745861981718971062892586028584676939517772872324326305381061627650965890624499020581666873992176562016377342431947327528336926570567988938144403174546101596304058558926577406241782602676406017696889597962818478749945516992188604534779897060677219351907570764406229301656161759690980826096226498943531391153909427437034051336820810954631852890747604452076486997438071677552135612966496845392683266404656624270567820079537041438645399588635665882729073298863119193196007131772881141057165872877405118345623965089291192773824178320690048561052392315202332199325981844993727258453550797037362681648684529848640204763041471847609904461940499230685266203538015494772256856058007093484384794754332420508919925945316696710054426686997708777250352485550805376232187818233641244946510111665965502583560457861754372619566308263406614901300316813951199243728580188525169424135707139021633746114353610575927632392315008665291247350697309338842073493567462816126195518408222354931351974533693093253966155946949362659054824409405180831547131443289315592711082019169807697665256723769187269555102772322219442082585535726859735910556931246647843517062550808794881732199113251047220449630148394288033296426599258472344693890742372081675513323490856452950171117849973837168424142144)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [81210228128424930135020552175613776175289932904796158351015069400838342091013912009317024257248703069,362233777625087423584090239209493115486,315253780981579327764073687243978748371762878282115934328102512695254134072693401321550733497537513989095185721700960,58660104773191749374289055485092143400702071839401478140834403,16855315787602300367602207955847615988974786412434810242337060056405359233024796360700422426571376,610788367604100194503930123262538976367367594511042710791552739916395906317536343866552100178209244537003506801947259,612019680297737521979313843265668464298776336363244755999926124151130926388438630481389320085202126427139708414964358,70000401249177130528006093800103825846417677399217346218685545421512669078166402500099546244320440967,3843429330152513503776612528894851494840629212362399922145917478081338901526318913909241640877298431529607839732247671439,22481225691589005205853617873297574731135758995,341199826641844751518021310731552661308747384385905263468018849359521747984975332793578554379019884246102474781273257248441873050,41650369463115814394289709415561743650195994295857692950074814048329004109204681289854547530290499530900027244958524339499893,1508689517490152494254841316128686142272415864283378559,253238136903611698644102522878816334723,41650369463115814394289709415561743650195994295857692950074814048329004109204681289854547530290499530900027244978318770025460,341199826641844751518021299532281803982405585271666215218375094896215761614899686170891569161052044837146095912508100863187858430,1227450119181435478393463384280404334009291690801449492042691254830617504330023877747779351308484494242815]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3037153364746926176255530850533347355128728248429279182628250506987744731504728332688843754424341986912060280687592267215608759684350793262760105033726845434347642594502923970949776131094822080557924861664852293475540001782474897605181147087533953450486713104619016115604323977694217867489967295628915060845239260741928420394074649197173010570031257149481374786170200334171664430830495339019779561512557680246917378223320710203732452045741263754355767519765840976826359119837258294158342734610114600236145401696308821835173804191206840541532515745896104902383563956689045505329521125327405540013161432892736325890078192343403109086242671044827321919395496074507984514705998104234964053705534367659427629728798243740624288037839345067022348534092439457467071685982307242755894109804574920995136215306743863444005087678886706585760167617795901340983132743114408914690432437664192087273844290046438194370223229894016786706669912492035091523262232613468472028313790370378109981486327407743563605959157497369485693934218325538948519914851887923278217828639134155864124294361502797414851657492306249771421687224740790550775470065660328725255812712757533875221881947530247380835648902567209032635874360714926972819923767113010425645652085979228011184676966662044888934458256063196652651265063911468386863608944880726666093522472155897780144853539439381745218404828519595687401207958725061396064501955710400118840808996309224704478903191058369225754718647984858771644972628320396647102147054260084906248475876688848119464821971477161588824310054425229771469826730981428143999118925809892924920209296595855172090152741692529658193280645716440501641210813974552797974204220450808334156000808821132403903012139396175502080438447253832376180276350993626834903865488618038122029147256613880067298143711522766548278367348457617248602049599244453974856837325904386989675978465122292505058025306665633474113902931025472542732330914575564655982539040677807544638919686987394974133267184769655875149847289148933505562416564161475391969053403583429965809099061815278577711572303910633171285863241949423534994067816422388688030173367511618749107873456951868725064754709500706843755512872613689711613526235923339000772472802125770656682184237759105703591157745188887112048427839763441752261751172786208243236155495704145819665207707374047322857950112993063978666333885876452728971532771507220001602237129215065715638460319216595582147965440412009165711576227861759320646285457603371376301061854246055915220358234759047623197710989393249140978207756103133813631794477180406396488443355846932602039455006377093148609213905511343062577778378244686346733659928679695814163978813240045284031462994242178440863022276010441738421425845070832668722983422727690136556432053806400453691313900964418291316)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3843429330152513503776612528894851494840629212362399922139334053511507223432557711485421734975283030132485284437608740086,56230216117080035276050,3843429330152513510496667441766485066375781047506561361174365685609853843776186306590546888383069968070290765583420077333,60129681276234955405197146345321829072263562515993586865482924858010796953450833004636819359010130445113833403671,6991157224825038281860560340952617491892431840779813622119893076724955001630275084546768557068113532707517723,5504970121663204878765143486906299974884015521694489191544590439153234843478325386588557496713672124855858460,591068576073496337915162291194602142916895754400164641941156672202813285452482739888531866215006999650562260242380061,31485373072609390622938009836706623445734434507672782481260045102187211526273481703866190989916760321373740401605337117996327,1897355629706364105291194581598889641295045234234166290802061395286113882481374504,315253780981579327764073687243978748371762878282115934328102512695254134072693401321550783023601861289513765262439724,469168619403400917852340893025081296509659634481945943792636751701873391753794074600899619739724171519302069517399389,57271559985766713605001710312962388631635818828287438354192150587218859329579389630973227493052104500772952192350,21156323113378593612130645163234704643370856438883071869057562902524083128922147582985368443954446360995911962098617035109727,22717160440945213770446130469057889,22897532762931136138740380981918692143624031275511271399367283791435467229760177163752305850901634944782164385863418651208604605686593014,3843429330152660325768071646142400794503216931393581945199034171909556639134413463951683513545469862845417152185049921015,40402652401343056378174717735890908904822333058071803147224034241767674136610533627028614726088874230076530364864624206100288405951206450537474019483332348799765709447683904663078923188693072827734758488777154475519]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 341716923892404508728441040446105118984254563921946937964628386942150889610241432927792032942795869376357501432719802278651910882631499771246089252569114984441931357329096227085265551856087240424844085283508181749612039288649781269435096577918564754506988127927698662844523696471455384170908485616600475369260329978690234989658806441505993151142486450880033255521611434728035379897808756968914469981480404911647620952190465277803304867375517979927255348555404853884913134230166608595606565563028686823153062704328582726035920849498382304146746182572664035503891223951745125222178691075644177477048310967492804717221345818826342873989351447542725466532518876532076204934257344338224524632572330485106522205610069827254298339636163423951784636356823403099021764603047144676356477539390680142822543701272354794296741645475450929102913362418126482376645193672657332862948501210246205799168300381493181366329155515635401219083877747573049877312422566439375687063889093860198051932438001446078682080697765339384236457633299602532949781942402263273650703960302944497166199842797317862677620170038042630661418411524775773949862614428214315066833609165984655199478955610096739485795080079887928473571295371271802464270916801083583116744168418692987707716421744505281058814405780607725103113301687828155409737344359280977095945586662788262325960851397482307185622578377016271587813603660022917112721038110807180750392360491046958564119696824854712178301359991445813076927854802316605071654638537097564823845614078979236984790142963449690260437799056030594205468063747424461888979635865269759774772493287214080096369409451767362258073496831649256965263111606358525607496611467156647882865119797117640835270843116033772689798758540933591099330843263547371990179258242534923512994169407481412404918152919594256492147374070918529440923426075985682945326703770663829482847712232308968933992365137184070905617966817363938634941015986430084686576941950332539674595180376954574378272363122159809625687058820114587808004465095428355812157631233868941849069866619019217283517390838390855437834154413845840860050731392115371638764329543778372559851351740446679808152858524583560520459108263552045076553733908725406606085851551057022169548388217924895319488186690972169468914647588122782705492420886472587274023770947816643947803057391509698780473915897147186942010080827343324175858977367383768976332839681376150583306113848875652780525159085076109436305346760592575660405176822050845948093630739987180443381046743240524006534974981352714886932338397762245301192095496659216452333603481132742695015357648514901968115525178281808865052081664346361667692948095882561390943184147463715433623932040426417157519152547713015264327158963706562974172120409205736510104960396445713714020203195505348470615468486118376060877004561941056326361217)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [265863855385792035113829416911774430880,149835219577743251895854166689197188237221629106308723353172441224747112264781489113663930007021958823,853412747171025180891181682243382761353774892919992444558822019065132520079703103698705525138338670032574,2582558973801097853043291645902673906661481498887093734015816788409395234941722206881269281836142366700063268612740331199,2582558973801097853043291645902673906661481498887093734015816788409395234941722206881269281836142366699901114834751698624,2582558973801097853043291645902673906661481498887093734015816788409395234941722206881269281836142366404753209655398872769,2582558973801097853043291645902673906661481498887093734015816788409395234941722206881269281766814097427313070373523797698,38483127561227945283700401274899749557099960727797355264660966223618317171062859995374143402752457610628077565635,2582558973801097853043291645902673906661481498887093734015816788409395234941722206881269281806431804133540333774136522437,315253780981579327764073687243978748371762878282115934328102635303881254265346949082104962948306175978578709347153607,38483127561227945283700401274899749557099960727797355264660966223618317171062859995374143402752295456850088933064,315253780981579327764073687243978748371762878282115934328102635303881254265346949082105042181306459592739872883979977,173312598944797438870574245177218700438494055947330124751319622702282881143952084969278020575766473319537938221472804152790857418,18172631882519243697446281116284844386281796317924223026682297701146284525562251227580368896093164423925057238945051351362653818078738123,38483127561227945283700401274899749557099960727797355264660966223618317171062859995374143402752295456849283626700,21156323113378593612130645163234704643370856438883071869178904055090210320138423990951426094682143910757574398358019012409037,38483127561227945283700401274899749557099960727797355264660966223618317171062859995374143400686224091797331752655,18173081055009856634332104922846840574488506495116170897073174365202617084626590760640920233492723159497835661653526114513777738616256216,469168619403382996066481021593609801616291365036094499415688581120296210781953768996133013978287780282153125671974661,270800010189558435521327448180059724537164272194670691133499838416503822488025517424536130097988381528111835740779381513489856291,469168619403382996066481021593609801616291365036094499415688581120296210781953768996133013978287780462321301901653888,3843429330152513503776612528894851495326422428069750241472410237844398979850645304472164395897438408277470206074399340523,141797514437424700308070407532950321151100605042375632292289938184335808613507713818779422465472623476994038557042093470306218353529809123327]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 37050330729482407688013636209946296267768797173216895777502630750655677714418118699098120849250366324262817159494380073711196979057998359491532052015725112563750751991565697059981967203101955549059123111757495002731105256600246465549666154629504391664460549739831361975950842890974248206499053682514136557083033499251397633622167951418215806451285710015198082003357813089453269497942100281867171162043552468612181782268547668259667569379556611941489051942451811661886784948337733140454803664654375823050367029328361292974244972480040389575651169276891232404407024922465388917494627008815175822197095063884721817626245336692653337050152953613720838433947079245574867321658625102722522828197652669188338687838044016028799035119802500149165889055103866563351711656531597526007180603430549237907453365065604640211686423452019322687747702106082952504492992816538492501819039652453826883562107558076264133165856204052501070393979064580227423540300583942444617380982727896827482826227618869046267740177880688814188073377236908210996355507514080261619678831610476374045022441935899134238533751387299161934540719485211850525987399557715139087577662549314022416108446740262555974900339637131815855700137561916713588048323697239365346386939779901781314855193567187071464587807211645456700591239890445997469127094689797272024475861486883515060314503315330821543745389669271063400407315122325582630517077875766097102360481202247521390351869010756233811013435853124693215111840840674855195972765628766499037471706111867721405384803630625320619985563035528824712398558110300831809769067116617242808421799035287663839802464976582772764618180090226821504392579061942841671553861172915451669821303559022516069690210697060836551566639140802505115395399778248373457312472153714438512580889251145357925325988030217716404471037294802274097263877289739702352362382463198178046575977855929335074452085676246286133079610664077036175838197799520923551957681460808207728609679026877181744910010813440973593848843230078974255581431886513146666016163332236229766198163582982246522731508578145320211238562475181282703247017245184862454180354346367583076776608068447377241882669956826516772258714560150465784124642337080044775248334547986602733635569794207653001617810535450759090361562434043580233773376836830459271349976511914458559000796959997373310986551661443619232778804286224957971550201312875258449415866167412276855660106573683210802589199915712436421613754945041535294066436145758304948712214135879614802825669635972600204638546956588301310800888414625029245018579472033945814877629000562098578285890956066517314734721803725333145929289506613558980197379832839632251628844483366231621841816256024369821792138084931406596740474521251147362262103645408631810195938969038581065567878983812368623720156953947772005916185701764589849082211351373990337030730863564492375684)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [671993423054590439302385679553991696152833925988096825139720512591947612729287766916957974511927511070836,315253780981579327764073687243978748371762878282115934328102635303881254265346949082186191630388029577506178769991816,1897355630921233230234462394688830590656699499200981110419047728342689780205107476,104176360738646555340931825560348800511498211929174888933485660768142848582607359203163912615990770156,319035490642062546810317863992880544238,1393946129285529041447329981539844532484591,2482857681396803834233300215789814867573232,2613538739664532636123942031534418876709362,38483127561227945283700401274899749557099960727797355264660966223618317171062859995374150656897508954983842822643,1512275603206753159145021236523344114677480574761341330928197125359492216396199869003526363259553596037901346123169505362391326352044129402337791]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 536189244467752034196750569253340321026637930347487637149967457915291388337670378805817561220466841632831509283528310785966901363991574381605432575200667887236602240759232503002440346414787315441078962013810002781042049240056279325867316623263054215057881199285617868702321877643076212653218052533116382581118297194691388009639458157119397733117598427298195399541931263343214383368079774340561216986735968991134765770816879085829695253221557161703427205699787540932677153073996955373591868503359925297777497215339384324683763015367658376364209520331390214924320933020981898859777865051603581011021237808174053050280909675814798140688221256572189896373608737645424004213117925213488716164981235750634466128879684789454109551709500791698426956545153076063451519414600967372690375785924324495488624542682042228191765064859879706074979739229062861475338621532615539046139395451510497682137975863836588089786653102103372217845868723593713289114708692121788104503803898461953478944317168194360700404732951499379996686235349502501345835253308585615481398153790051285098697137044658951440489628908778301851169906281991738590504867822336766397754883319476150923692954242773543705744052912407500944853605740595970602966434159354745214511953341984983325835296191683116934165470154949044015363322932671459093505791301254124445192938382525468427897072852879495249347945584349464355706675805108978112992095979078540761989714014140247025695844082469373293475266905453611259882100103961270632419556140690633919179989628387480793224948904406204213705840822259575377601147643069014981336660954369753910582174852192108705796217055591962292931684688023562489857745236863939643841227740640537663508955322484599515154101903541262286549631101054194916653586907204878100682060868800539308702366431686281887635590617572333998473146219669258290496940971527800124124568509210683899958459591656544672860037898827167906106055710814119220043695013546951193693091728842767990626723428581964676976519878351504815647304952341407379999162357866157854162130268099613141214069576636658317336280680824736151576048262024309984010542334991840569359445869447529179956446227658863689321152041501823135387959521534724769959992171142630889533264567439527561154739295404248777013122029252540800022308862947578777505767247766615711439200795654568196310437873804129538644395167155159512548112328671094919279557004194887890068858385171768417144254171794499394168369038098875445379708659580445419988011624268855593017227135637404521873360954526404180909025168051306497328772815891104530808115279613171759472516996196025758421325167171500346855242150373043874678269548368084048570724134584022201818678645883579128408982263548277840811252082674924942708511340715230256166603734660243577753476089389904876732698255858277043199488)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4697647407376458164514209140002410834606928799779950593830684353469032857795759276779070239503714073962461706,4697647407376458164514209140002410834606928799779950593830684353469032857795759276779070239341560295973829131,4697647407376458164514209140002410834606928799779950593830684353469032857795759276779070239341560295168522764,319035490642062546810317936560647977488,21156323113378593612130645163234704643370856438883071869057571130649765764642588497226320871065243308212618798080772184062483,3070196483567347374698796464673,329669314529129426577015202105607600685,70000401249177130528006093800103933714179530733112197745732844481275037838478768101724405302208609095,72151925790219533218929361624074655017670859399845694862263532987012616262523340142365860461890942194689555675977,17363168881202524053937175134747467,10304662537610266365696832958085968,64639231646947611530096566073468333968848636381522600850674145249078199278794401193963511158540413258702105623379,183777976545737803399740244,265862476033365630199739766800468425557,315253780981579327764073687243978748475530685955711553850333034458209570540356037684073963893754688790547253432531800,70000067436015626621618635808347629693356289476123391150890149201318915116074740152167838629386271577,356911509956673240540786779519797279589,315253780981579327764073687243978748371762878282115934328102635303881254265346949082186191636433987165435996305210214,3127258465526847449614228696034641170319499871382419963502705872595951951387252185643506227673611219024326213503293700969,70000401249177130528006093800103825846417677399217346218685545421512669078168821532330396220081159024,573443287033279424640564275981654916900250432525003681973530147128786523720264666257093226049362609683407,573443287266939673341987836993163248034936563866573415537375030694255650103908327627746526268835389094894,573443287033259053285425920410450541333853613254707283245234628343460407569746365950387550977414005898223,335774127095565655601565698897557298020767865356018775349648532785606063553711901932454229767574080858564609296223781233291803647]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 17749248161477520781464111103870050256613475042187005687680569090762857344039226391652733384687273311599374552410978698698860554069661320261564137673743505808030596453672888301530058765226260935251147003274149855930876126213390519295420223201547161164586729377221799451431274624361501143601626690035992436951141683300866328365163214442348304317384518775592342555088894074936313433963799603533362412051531979332855005368838319344182917687530638456195515868586432828351166440539819409932904989574411793561067535183523958961972593734496366285464297962387854729779228497117378889036660082140363383124936564218241248957142631236930904394680952579495401786895327492851257519333116527034364712504640528232558759667908585994859755935396230364178237590413483330342426395987704066965716742532565249532053956016630684474872227898421470015048659534860469666390020562577131093751141791762147976089083483132642011615211954610754550007790796908510058807409820532402647336688264390089297994165401485094736108979784085193533236589387804660431602051845663110087539345194284723164168432371469682399780629149608624567055286919479677474086165109735832965056457084837142213570333252015307389492750037786492149735777101905002738184883255756470735415581079966681204604354511780830057781516769017697265633339915904416644835139775473088326827141904148048854134812106838400309486701342602504430463285332382070624315691861844810481356841854206511840251818524071231303610395450272049093900145819442771270210774143794524888065809084200202719986238049759598911755569339035558576209859506851079037123894333726318830985636866239861851079214167637784636379362672420042488037605293016859190542995576067355497623557108784781897702411521693355098523343193378844939086689070210872492529604583312470265866619440138311365833715540173092325382906302232819817221328883842068463956597742135572087055863152078475245371294379354052087389353883007699258722787724258593079290038258505595275367501030452495430074934059886174356810570675496808847533924680584776295308821383390222554958179148973739923533506921800420840548364911489606770638477809791584420214635154510519318758323322842492025794824728093775397969783438516520259339808816715424216845067343648469355752963023589868792002734051327703261938676315546619700018137077335800384289933218307646422685200850630043768436811239810571095799492760356269995588932473799673433025777308048278375970803341543476104661238993589587078017919549215545881329122261135892111549332084794881977327828894851251907657863950828162686770862661993359501785945214538429395829579226269154928970509897982644935127393436893680106866357092477035987525032740023461357951924139536061385936215462836171685752336316553132588544666699602207423966556508331983880222049167056499759316676394921294705116316701087442406875489861549542497563161303028600225111210489471182288962585584851468507691630767397322032351069556976730994984261442315514493182947023712598708471665177734722022185627082551847816819042036950796427730476901373)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8544970855612442691406993872082986553517782885646648708335637868836995737080859644097560267832605]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 286 s22 15360 (Replay.Compact.unpack 286 15360 9406797956858466316869808830965545909293105370660265353862707862482956297496153417723149650049441793401818717253697311006122017328065201012661177171680480398603977585772066708225944014696311557190351904178580738363618048856139883666462253411886440368440828047608166340494163082621194864770110924670021321440188130118954472208478446457998735910129697565427424168996398160145079915249836337372513183255050443260857902966725799293894889554871586170348150609712215240378120255474941792815548303095957174052507398720977587844145124596804340023791179170192899112345315159731980592372603005173415317152557685141174667692016506618622771578036394461454685063919520684347524950152744116855782364266769877355339040551098629109660065836053378508332188796898853678619946331711508099704736984935899981904432509609620438266671086622819727614586078011740162758727781119597282182500989566896976287570682182147010000720723528317772388129821651326351187226836713578736055642694271032754130615012390975195591367937973279482081530648087168889483498622715341506451191699805502925260668576859034449890470356473871355122249556589506779084906516672687517184202181480734460263443897676379695153358392449395985929182568825727200414367573238509363489455205167652575562281257610839833852469051734679676553866151377870592352498512229165051635470736373599992248235391667387199244581175910519951399632746078201156522381839420379083557620329642952368756183614806222661044009608571703745647533015390938528892435439048183583833748817217283115487477081036729496798646652121220140219916160324380757536875736526777)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119414125989724976817892758695352394250791548421261845913873545512948947025928 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15645
  rw [show get s23 15645 = 119414125989724976817892758695352394250791548421261845913873545512948947025928 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119414125989724976817892758695352394250791548421261845913873545512948947025928)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b42 : f 42 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b88 : f 88 = false)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b104 : f 104 = false)
    (b106 : f 106 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 257 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119414125989724976817892758695352394250791548421261845913873545512948947025928 < 2^257 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 257, (119414125989724976817892758695352394250791548421261845913873545512948947025928 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=55 ∨ z.val=65 ∨ z.val=76 ∨ z.val=84 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=168 ∨ z.val=176 ∨ z.val=193 ∨ z.val=205 ∨ z.val=208 ∨ z.val=213 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b42,b48,b49,b56,b61,b65,b77,b84,b88,b96,b102,b104,b106,b112,b113,b120,b125,b128] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b42 : total t p u 42 = false := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b88 : total t p u 88 = false := by
    have eq : total t p u 88 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b104 : total t p u 104 = false := by
    have eq : total t p u 104 = true ↔ (∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 39 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 39 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b106 : total t p u 106 = true := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b128 : total t p u 128 = false := by
    have eq : total t p u 128 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b42 b48 b49 b56 b61 b65 b77 b84 b88 b96 b102 b104 b106 b112 b113 b120 b125 b128
