import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 653673446877058981934644903940) (leaf 4227337)) (.fork (leaf 25840603750407) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4374799) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 30238650343447) (leaf 30238247673863)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4342041) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 703197093815532109814848192524)) (.fork (leaf 4342045) (.fork (leaf 17044242358287) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528777241) (.fork (leaf 713101822022495500225963294736) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))) (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111849844781) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95115071168557)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4374835) (.fork (leaf 99513654485043) (leaf 99513654485013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 100613300346919) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897)))) (.fork (.fork (leaf 67624059232283) (leaf 34638576050203)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 69823216705583)))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 831958574674831012416107118608))) (.fork (.fork (leaf 70926084087889) (leaf 4260177)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 65427317907539) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769369) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725718556701))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 70926621089897) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929839) (leaf 62129856897071)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 67627683438675)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69826975227999))) (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 74225961426947)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 81923079708803)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 4571525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4538759) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 88520417992845)) (.fork (leaf 88520417992841) (.fork (leaf 88520417976457) (leaf 114909770817673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 1005271996146377638875499642902) (leaf 1005271995260933923337441165334)) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 88521223397525))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 1025081454921766890906921844766) (leaf 4407711)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4424097) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128105521160359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128105521160357) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 96218744414255)) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 105015105871919))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 97318524526761)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 102816619585587) (.fork (leaf 133602945163315) (leaf 101717107974323)))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 105015642841255) (.fork (leaf 105015642742839) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 1084509830362490931464203714710) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 106115288719529)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 105015911276699) (leaf 105015911211163)))) (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 141300197744829) (leaf 106115691389089))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4587975) (leaf 128107668906181))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 122609439694991)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 120410953392339) (.fork (leaf 117112149942421) (leaf 134705007239381)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 134704738771029) (.fork (leaf 119311307022421) (leaf 121510330671189)))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 119311441256535))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 119311441764553) (leaf 1168690358751333830316596068440)))) (.fork (.fork (leaf 4473305) (leaf 4538841)) (.fork (leaf 4587993) (.fork (leaf 122610379350171) (leaf 121510733373595)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 74, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 121510733455565) (leaf 139103053766861))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4440541) (leaf 122610245099727))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 133606166782051) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (.fork (leaf 4588005) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 128108474212521)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 131407411962027))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 131407411798191)))) (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4555247) (leaf 4588015)) (.fork (leaf 141303419347177) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028021) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 135805189939383) (.fork (leaf 141303956299993) (leaf 4497955)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768221) (leaf 141304224719069)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751809)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084220674327277469824) (leaf 4424193))) (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 99517546799151) (leaf 99517815234611)) (.fork (leaf 117110135758901) (.fork (leaf 138000991215671) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 1138755) (leaf 13422362635)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 10939990040)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 131953610063926) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16912449603) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 138552156323916)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 131955623329876)))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743755) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 20335165456) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 20872036368) (leaf 22885302288)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 28522446864) (.fork (leaf 28790882320) (leaf 28925100048)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 21 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31072583696)))) (.fork (.fork (leaf 32548978704) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2482323) (leaf 2531475))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3743891) (.fork (leaf 3842195) (leaf 3858579)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 49 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 35 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 20335231000)) (.fork (leaf 20737884184) (leaf 23690674200))) (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 33354350616)))) (.fork (.fork (leaf 2531363) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3088547) (leaf 3121187)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (leaf 3580067) (leaf 3678371)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18859016238) (.fork (leaf 20738064430) (leaf 23690854446)))) (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 28791128110)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 29462216750)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (.fork (leaf 18859065396) (leaf 19127500852))))) (.fork (.fork (.fork (leaf 20335460404) (leaf 23019814964)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25569951796) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28791177268)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 42 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18859081782)))) (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 22885613622) (.fork (leaf 23690919990) (leaf 24764661814))))) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 28791193654)))) (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31609765942)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 41 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 19 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 35 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18859229256) (leaf 20335624264)))) (.fork (.fork (leaf 22885761096) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25301680200) (leaf 25704333384))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 27717599304)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (leaf 29462429768)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 31609913416)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 41 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 13 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 21 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 34160050248)) (.fork (leaf 18859262028) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180)))) (.fork (.fork (leaf 30670422092) (leaf 33354776652)) (.fork (leaf 34160083020) (.fork (leaf 18859278414) (leaf 20335673422)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738326606) (leaf 22885810254)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358)))) (.fork (.fork (leaf 25570164814) (leaf 26107035726)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198))))) (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (.fork (leaf 31475744846) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (leaf 18859327572)) (.fork (leaf 19127763028) (.fork (leaf 20335722580) (leaf 20738375764)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 41 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 1 1 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 41 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 13 0 (by decide)),⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25301778516) (leaf 25570213972))) (.fork (.fork (leaf 25704431700) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 29328310356) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 30133633110)))) (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 25302007920)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 62 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 29328539760) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 33355071600) (.fork (leaf 18859655292) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 20738703484) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26107412604)))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28791767164) (.fork (leaf 30670815356) (leaf 30939250812)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 21 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 653673446877058981934644903940) (leaf 4227337)) (.fork (leaf 25840603750407) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4374799) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 30238650343447) (leaf 30238247673863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4342041) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 703197093815532109814848192524)) (.fork (leaf 4342045) (.fork (leaf 17044242358287) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528777241) (.fork (leaf 713101822022495500225963294736) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))) (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111849844781) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95115071168557)))))) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4374835) (.fork (leaf 99513654485043) (leaf 99513654485013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 100613300346919) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897)))) (.fork (.fork (leaf 67624059232283) (leaf 34638576050203)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 69823216705583)))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 4399639))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 831958574674831012416107118608))) (.fork (.fork (leaf 70926084087889) (leaf 4260177)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 65427317907539) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769369) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 67626341195803) (leaf 67626072694811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725718556701))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 70926621089897) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929839) (leaf 62129856897071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69826975227999))) (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 74225961426947)))))) (.fork (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 81923079708803)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 4571525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4538759) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 88520417992845)) (.fork (leaf 88520417992841) (.fork (leaf 88520417976457) (leaf 114909770817673)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 1005271996146377638875499642902) (leaf 1005271995260933923337441165334)) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 88521223397525))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 1025081454921766890906921844766) (leaf 4407711)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4424097) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128105521160359))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128105521160357) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 96218744414255)) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 105015105871919))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 102816619585587) (.fork (leaf 133602945163315) (leaf 101717107974323)))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 105015642841255) (.fork (leaf 105015642742839) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 1084509830362490931464203714710) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 105015911276699) (leaf 105015911211163)))) (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 141300197744829) (leaf 106115691389089))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4587975) (leaf 128107668906181))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 122609439694991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 120410953392339) (.fork (leaf 117112149942421) (leaf 134705007239381)))))) (.fork (.fork (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 134704738771029) (.fork (leaf 119311307022421) (leaf 121510330671189)))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 119311441256535))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 119311441764553) (leaf 1168690358751333830316596068440)))) (.fork (.fork (leaf 4473305) (leaf 4538841)) (.fork (leaf 4587993) (.fork (leaf 122610379350171) (leaf 121510733373595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 121510733455565) (leaf 139103053766861))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4440541) (leaf 122610245099727))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 133606166782051) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (.fork (leaf 4588005) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 131407411962027))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 131407411798191)))) (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4555247) (leaf 4588015)) (.fork (leaf 141303419347177) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028021) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 135805189939383) (.fork (leaf 141303956299993) (leaf 4497955)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768221) (leaf 141304224719069)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084220674327277469824) (leaf 4424193))) (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 99517546799151) (leaf 99517815234611)) (.fork (leaf 117110135758901) (.fork (leaf 138000991215671) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 1138755) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 131953610063926) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16912449603) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 138552156323916)))))) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 131955623329876)))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 138554572243056) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743755) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 20335165456) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 20872036368) (leaf 22885302288)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 28522446864) (.fork (leaf 28790882320) (leaf 28925100048)))))) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31072583696)))) (.fork (.fork (leaf 32548978704) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2482323) (leaf 2531475))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3743891) (.fork (leaf 3842195) (leaf 3858579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 20335231000)) (.fork (leaf 20737884184) (leaf 23690674200))) (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 33354350616)))) (.fork (.fork (leaf 2531363) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3088547) (leaf 3121187)))))) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (leaf 3580067) (leaf 3678371)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18859016238) (.fork (leaf 20738064430) (leaf 23690854446)))) (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 28791128110))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 29462216750)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (.fork (leaf 18859065396) (leaf 19127500852))))) (.fork (.fork (.fork (leaf 20335460404) (leaf 23019814964)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25569951796) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28791177268)))))) (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18859081782)))) (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 22885613622) (.fork (leaf 23690919990) (leaf 24764661814))))) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 28791193654)))) (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31609765942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))))) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18859229256) (leaf 20335624264)))) (.fork (.fork (leaf 22885761096) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25301680200) (leaf 25704333384))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 27717599304)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (leaf 29462429768)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 31609913416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 34160050248)) (.fork (leaf 18859262028) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180)))) (.fork (.fork (leaf 30670422092) (leaf 33354776652)) (.fork (leaf 34160083020) (.fork (leaf 18859278414) (leaf 20335673422)))))) (.fork (.fork (.fork (.fork (leaf 20738326606) (leaf 22885810254)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358)))) (.fork (.fork (leaf 25570164814) (leaf 26107035726)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198))))) (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (.fork (leaf 31475744846) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (leaf 18859327572)) (.fork (leaf 19127763028) (.fork (leaf 20335722580) (leaf 20738375764))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25301778516) (leaf 25570213972))) (.fork (.fork (leaf 25704431700) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 29328310356) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 30133633110)))) (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 25302007920)))))) (.fork (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 29328539760) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 33355071600) (.fork (leaf 18859655292) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 20738703484) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26107412604)))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28791767164) (.fork (leaf 30670815356) (leaf 30939250812))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,29856945013238511299420266272559110,244597423605448176702958263867608043532,3644649027684030516660369002526,186104251986542214890497141950568992799,186104251986539797038821883895200616481,186104982787173698806800377174794473508,43974660955555465882030788471492645,204715715923834479875035254791665913896,252573765106094788093570493781053444138,22717804197570936019325552790081580,2795589178279578608743152335584827031729545696354209435696,43567507215594198805125342282715186,42512821916204311943080085215842356,252573765106100831984798803976665862199,24502874215652749248897149037776958,3763488851832612090560235606080,19180040270022906191279623248289334568771031106,4536095224758256227553485590595,32886730854116157514563312765433374896712696565831,25151990491887668129870123727786061,40161567950068951842328705229721688,24502874215652748996693369538679022,2308629783299049774904388932634775343337761,204715716399240931661029344854877540643,13738239170499473369203402596375472641592135972,79197606182,281811994949073091083036218040371122471,34400878286054996355003299541553450,140940972331,145237709100,3644650234838908657026756776239,2439314167801031911181859215795346656301362,281815159004971260743622292214492959028,3644650234838908665822849798453,41216362200273177183272971102196024,337644682622678749505226878858565652795,24989711405599679413259709092335933,233962301564954217193286210091148644673,42269670743487100654289191162679619,29856974738307892383682901658997060,139865002311,149533528392,3347527697054309484932488565065,146311647564,281811264772426257750606996552715342158,3644632100508856551023087980879,142011240784,3723878398533872701730916634964,30506011848043778176203174583112022,2991094064391856910206391095640,249914984615784383621548223609961156954,329668097554835392535778668967513035099,249914984595977343288003923809345999200,265862232723678548598829126245079847266,34401264525765547754731697400451429,186104252075671479867369263687937560935,43162096766047774152942870219264360,24989711368122979023220606944547178,186104251986539797038821883895201075563,751328401830199965595201289394025873053751355124289900,43242750948432238402841872903016814,1676988604278473241580881439276315462734191,285803329997958015855437189731939979636,30830530399284353119650688324735349,281816538773338266188432059822844940662,24527766006029240341430804638392995069728979697643829207500089065007812434417269870968,24649197633180991640719382321755925708662596706830578940698738161834252886125375394169,24649197633179997735307450596138722248020693980118033778177646686567195141933093097850,24892060887484494239296538693063281911407746558588456092941043975828808245278329540987,23434881361664693301259226751742457723996209722173467880061428865601660368413836972413,3723878398533908730527130325376,289791500574972739693747890257252716929,265862476172014914599720371986606068098,285803329829594543882776625237187826051,297767842154862020708585894520412967302,265862395022569459364472591800288678282,32454242362093741088905258800255373,66172145064436149133767283624419652675894222871246064419032890920130344547886500112455738814519316879,4912455596463784758257670164881,37321971159045143031472553543995795,4437082994599965164110731022740,7276496307059095420987310499623316160505245406969978740696033904071631615053539617796293243965846,149533594007,34887794776707811614253449079099801,244597423595537402833829644264231375258,4952060006904763897976056320411,281815158995077412869076037362729095580,253903155380969617994779996591278756253,42594189297145527381072347183255967,281815565128544398711162796566763540897,35374632025900666463176820036080035,2994112061282866252616064994806173189174339705807312031463168476688435441176154532,2504646385162247045344412018594736892187047,2177945404801393765991652593900755492540843,2994112061282771886218100463960146826803902718470497892297647542285535086788481452,4912455596463820795857493037485,329669314529129430118844100839923421615,10348640242513888695765120031128780664122118577,33816018254495933023985101316330636881366571268358338446750801430143930142479169884594,329669314529127012267078770800868200883,44542568424457712653901311507501493,40242836246231324181125711494943159,41945152189828673927506035142103480,311559842919022054320755942433094665950332833844031164734171708833236330517003114614002549666673153744901751733490105,209166600646522344594739642,30830976061325863755319075577106877,30830976061325863755319076650914240,1137509385371621685994188157317080332076561649256305090,30506011848044368562085525836173763,34400779250852148744550678072136135,200727545010068633427437175704557556170,33330351031439500756255235839624757154705969558595303566437848327709204071177867760076,305741993383089884747231710163694391758,30830530399284353119650679734309329,2911758290802529200292499755474,30506011848043777671793419247849939,3941850149484205748954369036756,4476666848432088471460024291797,200727545178486508832921899181491556823,1383005856507937219655295756560047774142849795557298650,156866754083247740392089544685880349149,2674044785497858175912212894174,904031575804392245143645056591249485087655456158093792,24502874146735860711267074377716193,249905249059177049409469909313231000035,1393924860663872436579984627290353708044776,390031186021282431462240151168175069245660015033102258272987779564,62889933834600638343079213797294615437665035861122904118636140547101004862567475935178710798127600112,244597423595537402833757533893366813169,32662736456387410522974386320357357537977373914797014177948293614784425386099163533810,7610317618198816265807127561253505768841154752767359503705170708342647321217112273660819876090358,25317019707658872473560170985180926672235773054631111613214877940459193557666968900087,265862475865002157194043504385235358201,56328181660247623923332376832531895866939799324893734891301249895089318982548558404632828304700150269,289791419692923541869961864077247123967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1119081089059080520042366133693380522339272113020875971920013543337880325798405544573014711976276250620286568952710941071594088740614549549250012276441269321145607396963139829215532184944413585163230920619843037217307194646977177452545258345707455597108808120818112592551492542382629901167440323058366326850303143071778771314136698251781197564269254980416544630661690605245721171483640376015700722823477550647907117733335140630385311439870454017308240106839723033907191004225100986661604585397411805886229499921180386396721918606718998193242761457718148166377309969843167947320950899148910325855661387433714944519655865028701443950820341228658241265688350492018594951481025731539989394113265941673513927352055327119450652652930431511623931820992197608746722062540630349758856963628607732066783296667389225639066500738602242942776017782499574510560739605225842336793520866525293568567820417388118574184973708935584909164788692567769832694770648796861930825796663623231166075703042818536717004594674407302549019914983243078918347488335604010441831731803345725569256686140273551746022437120672583635436827123974040046383560935203617056346154041976253476100798342514875814948318677665864509784397496496994166506876527188838904644732605722523049542212501294557507936187785131162727568168713378371796838554008074595915328617119087774240183517271445257893145831932383574895934080986374507952191106760657180940744765688865638520392572433165298070977735829696694691183369790383301602590516958141585764485712080741232980523045902384587523856283943035924557563635915679181628986278850572714157752230750127581722888489877039573643797613211654671867471320886127290730934002553722680223921636755852843441275519583136548389348214701543073461324854143445611074569685973850005153134333805038758152359586140507100956882960788787109277794660733237876844779191511388092839794762524546629877351364286691406639328717452882872610895603337738428862306741254703411916659638432859401583304383501127467461721930542005457154429731942341675045255209782036736271020383702649261543478894511731873234731073395601907910017368076675365785065748112299767441177568610055635280624921533907948926843499046325428365426843380544692515800774228687268563508587778104445729969378441726710218004236378582314477444969073272207886661021105045538282169562930455005260956376498943021002476052337887127941666527584634404024681023179815253425710573382833958351514994058117156504712937607814926308415565776218693195298325038194176835374256492811345570080091893938122795424941536649889432185638047892428214826767376510108083083307227013306427348797599084467124351663061625420995983069703865822777719252936979762774034605357337763898785319718270732980427733753058539463614661413782059373007447278381051136933826943857126093364285388214034725116791426803830480924813374648234254752903342649045593386495307432731220216534982272229031746686069843084186062835004088349743472712609717617861147141389934854477597645796651431211511987489446564173719356926993152424723710183613278979158178467880392476916903125641616051287515044482763731234732307649486690347805338828070930360431714725112332652627362442468383671740544528371599816344577726073786786874936142820860145946061272085499445376180392780666704614754697841637738409850008430778291028119862863358202219444421324817992771220343396438914240277204918124957601589361681270171115051516598555801699871174180226540886465501856328837433053618332320442615834)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30506011848043778158188776342065667,34401264537855543892709526683783686,42837340469862738669863241236419083,43486615319706200879726026239840782,33269820485207950857636718166239707196303126052000807778339484992827832975225791189523,33512654096736166991501650904592647059633426906882325218495961544045196010876442251796,44461359499843887198057040104985110,45434994447018386152554990564086297,138791064090,138791326235,138791195164,138790015517,138792243742,138793685535,41944676733798531495709248820711968,41944914447302065171209562179834401,139867361826,139865985571,139866051108,42269433000960491897992718200410661,145238495782,145237447207,145236660777,145236922922,145238626860,145238757933,32844683808383068488525370362918877428045367848832268686124895225274477999876565635630,32844861665033572623373085874122062435475099555958152258065651028197447662837151830575,43893452030941640426186517068976688,146310599218,146312368692,146312434229,146312958518,146313744951,33087517419911284622390303101271817291375668703713786126281371776491841035527216697912,44218049870799285927118155486925369,140937761338,140939727419,142014452284,42918232394773811676058716882440765,42918707850803954107855503203832382,143087669823,143085310528,143085572675,143087211076,143087276613,43242988661935772078342186262139462,144159969863,144159904328,144158724681,144159511114,147385389643,147384996428,147386045005,147386569294,147387486799,147384341073,147387093586,148457951827,148461097556,148458738261,148459917911,33573184642967716890120168577977697018036270413476821006594324878926567106828518822489,44867007691916920606535985130705498,149531693659,149534052956,149533659743,33816196111146437158832816827533821888796302975484222018691557233066899805439756079712,150605435489,150606221922,34058851866024149157850034054683576744696872123239855886907277981361293178129820947045,43243404621879115461828206064210534,43243642335384419916664407853503079,119643176755431519341325997778791699048,140910824688019188708049282560881463913,43811946032154885476094455557788266,44217594224227918884573400583508587,44542112777886345611356556604084844,44866631331544772338139712624661101,45191149885203199064922868645237358,45515668438861625791706024665813615,167498630502384936122017563281205629552,136926386599331871045230000882409673329,43893095480028267547037878207058546,45191169694661974454170502289363571,44785739406633699313910045381366388,146231307326078937743885203989286752885,43893333193531506056603218662593142,43812342201985809133755960339599991,19148456740462739700920832449974904,45110416416619516040888584421905017,19148456740462739700920826275926650,44217990394058842542234905365320315,44867027501375695995801217406472828,45516064608692549449367529447625341,156864157657488472107364418473562870398,156864157617870763629943417648714355327,156864157617871972998593020418441286272,156865131292377609901809105535169204865,156864157677295512735930502871948923522,167501875925639862725580610421598851715,45110495702818734796936891365200517,162184964378319169524951593471523164806,40242836246231619887554211526120071,2994112061282866252616065019335082405972775841997537745056163215943336478810575496,3008935257956664018642502724823721399983227137064279655847013935770782823013159561,3008935257956542692298272777848965118166588620619877170187701011543847063224062602,37159692081219635016118158491751051,5031294213900534324130001359500,37322020676646271670718814619046541,32291636424574613711617968346075790,4437086614293784211702045217423,4437010451524426632295009489552,30830500683885788332523516058833553,30830500677841897104213320446415506,3723878398533908730527935632019,3723878398533872701730916668052,3723878398533908756916214698645,5070913132336882697309109883542,4952064843050818288247934423703,3723869935610413541557664486040,3763492480381300689683561190041,3723878398533908756920510714522,2614616411532981747643557483163,3644650234838872628229737812636,4417277155518394959670354580125,3327718237245794467389037351582,4912455596463784758257938600607,29856974740725743914825768683082400,3941811461496542637806823084705,3941850147122770305940413682338,4674761435005335321266384278179,2753282622960706511864854680228,2852291226636452418628463628965,3347527697054273456135469601446,4714380351965818014969986159271,5031297842006212819711761978024,4912455596463820795851050586793,4912437462133768681051288769194,4892646137688395506226247963307,4833217762395335503453115126444,280485769175771770241790212776003834541,4120135273887592216790255014574,4892646137836059539611007259311,4437086614293820240499064181424,4437086614293820249297305211569,4437086614293820249295157203634,3644650234838908665829293298355,3644650234838908665829292249780,4496476307207549781085215986357,28559851264043388645279596993843894,40242687689799242252902669551702711,281816538773338265745710202053815702200,36348613544294680262278551577203385,265862394982951749853871815225852302010,29856964829951874714095794441851579,40242836246231324739633639013782204,41216391921713714539212265485669053,34401264525766285732600836907078334,30506001937269170889557269914817215,30507200268063640538086415674380992,2341313509524280540927540774751361975096001,29856964829951874786206165306413762,7610378735246167284747882616153853248827230204590219324829860595724801328363288289708464763572931,6875998737823196279703659281314928694694799710303715039016602490774984200848050540813167261848260,265862475865004575045682733644121641670,7810590850232421268740708244688253080111545369756752048189122073564391249270427511894623002301128,30506011848043777960030392737829577,35374939035030261663501614721929931,2896650335649181557428597256690425469670093,281815240302981611722361493741374804686,30506011848043778176203183173145295,303082807254490927556011996220332708560,2896563935180329289225474785376220488995537,181245115373247317113187939999496747845973966066389,2341300877963929563555027906908830953804502,265862394982955378107340423002442961623,265862476172014914599450145013847560920,281815158995077412869040008558193939162,10348678368097500151653711845549309515910615775,522112960623697942949552508233518733760988221335594483202061969282179222579716192570255940950821111398610867593941732,305741587804228498985678562294759822054,372202987712335879953086845153663128297,36347989618887365047954577283879659,2236765475764644669361478535743140333364420163832658775748556805635433458371475542157388419820,163707095676245912167820605346989001079831575925489,36347989610424589072672802137445112,30830976061325863755319075576910586,1263261749083912920786357703147558789714685,32844735684145881116109839152225707212328227961200408220285280207575676065000150536959,15353352114798301296084837790235573947390346155045546585148317993967148857726732259493551713030913,147926982122845342860136855877506479587463682130273600605334544239757647790664150584779142960169620229,6039725808041647877339544130109907239223564864956371170596897389024082,30506011840787714159041206554366851,2308629782568823610469485178274284269999018,303082807244587407241764982834264806316,303081428020921273522829946884962128813,2814898823222011153470953464510555282019246,30830530399283615249872336041448368,305740289611161949215212099532488086450,4014558846679475540925042548922244879570113460,168165110917787155334188282055131665336,244591987919657472651178308204752180155,1047161333568377370774434932446712298646443921458903894409688605860066358790107277138078471162,253903155390880393487528392234463106043,163707095806914341065460975316924850280854010991615]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 92137373815778706538484515253294621596508668411833396606546970987683720192096842686151672573053621170082049417075941700436861303261288789027108745409505142027983015817290892292152994299922114662307718082653212779042323789321485268044821573909358728485665767206388809320362229524196543301617828307035924099876651192690876736579072908616991849299399514258316051644304369664368111785964316232410725217208412621023725876850012127298013081877000017718455511624500296056063925364738693573656641849330010810348668139589446717153529684146280589373966408326201532770771920754415945178463779574731381665729590378422198023159851689646847662397518697040537397477864702627257278504585152520809363295664195721288951585523014458404742880280290250602282503006621350195989035881327586892025514743763173862255398616217479427925157520845025408952140666696691075575094252641821657097405820364815989386450954365994256919744287996877960297128325624109248829203815888620602587116665241857954231566685293017929665988328729310157628413287022585257492784268372404785479260612746140510322039775651125494395474879822811281293070864623046916872642816623433073908323134806977213641242679134808600558936459034668732992198746748942680972797061855722739124375092870844177295540265829033628012941195471668387780390197472531063701933862166570265620758378633745796270070832251599900374910069412233075321023869169036859282445991853015657084270587100904042663291903704600742428608619977800329485033755611367970572856110953361375337577576691190839689196917008992676688706571592513322548452209861283068943015981395806735413658243428335348071013668945482807392262409691614988557996572861625346999734801416600848230558714069358157840299632251167301893914647087879663249887381746639680329503220065637565620510238183601762654282293032611596171623537168209773994909789958301913337500584382740678236192041149576725673777081706255196378543049787428452600784193308698150635750736678006349335750414505326184154715696296454667355162735692028571266555492900617680904625626415607649240738230042054623488392488266526586686573413881811884375446048684915940524718280926881824618437503689137207727638193160030865613838992608543183107148286302150166232896995626684581805694684137232994834768144875201466545482045496695230897078036766327064910330551366327142147646822959409441523414552716669009657220020798785373461736648055981897873296838253287156398933930569875417008575203311238801533707322624045217211269431137373725504609568428831555978111620102900952701804814372108414351469391105253652549247937526280030404233989084029453682748196213318231375835318051305609427717455818407955703142839307362814480031790153265404147546164701184203617836197404112074084619713797591455342316104992358402033724461328281834490784627954162124991216836740010618027328288044620042226595622314609200590207616617189786748850156946251559105206651875071645252577357552550065151481446056688680410794153519807312746315955127703325989506301291014338399401853182342725450512924686284129150682085960953518200955886498637456808047428465831061676842433714955808194423030768513572842200571025950044574032469203559100462596928198208387292480706830213063743256040690605713050772088251271184938919332025531031025117298004345661369626797615127999030489248349595403048852823876970718503520006269759053369569876628998206393165143919006389558166407504615261501153733087068171706357459163243496912333608660431577821427645303295418020255965559226109970234267536061242568048280566196652693437065172113085560781450965775893283707327622899294936079797435640537308487519099871758849987087453845216823859509735650844962451374852789473688421334155019841228555484750712016687317831298678603150071986032978868088479123233343793247659354478723796878711191513099789972964394610)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36348613544294680244246560344675328,36348613544294975356125141701792770,2232717268080647982131989501114388079457685712576980956511735209266487386487040173589920224259,273042660615801351240414860320207560225148945780348407284680008564726894859141114321441796,272548494638796206439200292127132927714386200750089279930058150656537576393632613998793734,233962301564954217193286221088143971336,1677031144686099795064038543006562897466378,2341280274929994897358997897899396608463883,7576889854842985008115701875935555472467250367650119217359256026787642996850842579529720343827471,7676993876294023235239161840490065361043095197890979506669450750378540632637631339743494969758736,3049098175319011596558681878287285693027345,34058851866024149157850034054683597698246069543846979479368139991893672468849749398547,265862475865002153651944363268621472788,174443973988401363246565036099699655027577094983116954663274222613,36997412994932088985341109347816471,32453885830526723783090145503745049,34238985495089327422093531833013275,11280538137644487117459915507465246349910508161107757503518,23934372461785990591040876000121887,7610378735246167284747882616153853248827230225543768522250467719317262190373820668999184692024354,33573184642967716890120168577977717971585467834083944599055186889458946397548447274020,285803329859305104825625751834766808101,1341090720299871455868478214488672755377476238050759719,233962301564951795799709984695933473832,7677075364199310879090801024353283865185234985498981621722545366511751204807522007788887753626666,32453905642403350847595833979311148,372203474559489802933572223882201469999,233962301564954217783582020451196474418,265862476172013705378482625205320029235,305742966938750860027394045231904461877,27748455804794756830026510030836791,281815159173344405303593612030386639928,253903155390880392306648525745857991740,8444736453413127418820303184384862083795993432176795748597982022345417199941411166268041537786943,353595011675925481313622101479824364608,305741587804222453913786439643521487937,2994112061282771886219104800237808695726116444778211118924223919156649332310545474,1644360053834124907877494536832538210931780,1229744544490760251486601893687404668766523345478251605177027510291454689906025588718963754059009251349573,46826839702944776074259020208796829101930893521090981702463574285910283342,30506011845625926320820933382345807,36348613544294680244259755021210771,303082807244587407241764982818158679200,30506011848043777833923005833188546,45191318289781158529746954191279301,37322139518890043049210806425490631,36997412993724048717548217946084572,303082807244587407094082820692123063519,30506011840789484884347094132561141,542082212301107248347612835085900783029823987242863357671519456382173718356469571834989965777055318021390,1677031148742631301095789977472634523882768,36348613544294532688325962169226514,2853011777545171869053897302618575758234899,337644682622688423272516633379289797910,4912455596463820727671933408537,36348613611995263976402144514282779,30830520495764334128664042811561245,204715715527663444600999124053932512542,11330096293040006539402480719477573655202960679,124841732451522432453848604291923865989167114612661582712414891914370711752210159812220203,5476929649892202222477537252652,59609491623872335128151261355099030668671900416055097652413079613476751233216793556640780376850568494,156864157617870762744337563727712851247,44866938387828230500183356050052400,5358087406120805716087221327154,19148842992262549350840910433326387,446096283949101959950210358,353583896776798888393265819896591226168,359575808550021545641751071300835677497,32846217821981284453482341831328272525448607969589119092317289959347414833018035508538,7810627522848056318312590345369758690210946447295044493734478438867129594992718626940435470751035,19148843016445345784024781799429438,289791500574969112473386972039515608383,2814900155290158316873581431276759979201856,289791500535351403996074101564446774594,3971604240612295381216374363460,269408099157023010857464874322448136472502234062624072,337644682622696886934710375181049501001,29857420391886331842123347839522125,3836087548218650282393803440915119821295818063,285803329829580036330057194135986017617,36347989618887069809970807240136019,40242836260739172444772137492321620,150114232847646755805031626572954582964606308401636019123629187179872926307104417433103037629574157656,150114232847631836107939332973689921497162305682592555345058399081491444364358147987193817302412301658,204715715923878005484186006542571312475,200727545634048443732645679314963469661,265862394982954168886535065768265520478,2373936748168258671530386697252357323494751,303083537579696611560004540344373089632,40242687689799242252957645939316066,5137999136997509149593126450000812747398782527365013488611814523356605508805216364431805134662789725505721701,281815159094115033863545688613008446825,10794834846150292915268020629002363708123714922,30506011845625926320801133582128492,281816538773349146078086733716388058477,34400957516636542958292661924271470,627197160278016253612442193603614837328952945234986998120828639239513931696583505576126151125797758571888,36348613544293647100473243922863474,3723877189608053087101741962612,372203474579310141894088338353777874294,863799746391689558334497458146162086012777518961845730246604818821785809119509722303193159032,3723869935610413561348873786748,254547866806939998449829159141972161961039775893834097388166570520002359092228890064360341382240921005249196420739746963590223234,10544838494668413763817148472316243839324755123876230600069,29856964829951874786206165037913478,5137999136997509149593126450000812747398782527365013488611814523356605508806027710343224917447739382868219272,353584464694173729691511836379152717194,3763488853013491957046961411467,305742967166545125882749791263095395725,353584464743682867896637870471059150223,1377018814961397298710094143134070100016189727008232848,11280538132163766671033091220603819863560642821651993859474,3723878398533908730527935534484,30506011848043778176200975827375509,353584951580955029456525739244800513431,206045106139284562441307294615890335129,252563705030939839788697532302248220058,186104252313394660267135303733100156316,206045106198746787804854419809362548126,5137999136997509149593126450000812747398782527365013488614807678709859197317083513076750145835141545213564322,305741506674584039602324779197553579428,14151859403113353476872576598435248873922239102017600852696753978418188077497868925934774098859438,200728924837970407902619165202551575983,16414992837470811285772380415862474390933771698,265862232476086909831791068532863112629,6475497085066870740449007823383752812488645400554935044002585622819711545037714430424741522707896,30506011848044368562078928765490618,289786957275600183955413381805773591996,34400878286054996354937320522388925,40242836260739172552926703639762366,41216391921714895004714603023603135,4437086614293820233901189404096,24502874167286566609022247913330114,372202663164052316589805480618274985412,22717804256813466701143979221194181,36348583891762914624417102766183881,37321971167507476194809173950993867,2504641069548526305335372002714241869419981,33269820485208503132150778974864996630387432396063263606361490147946759153475289355727,305741993452420571576293064305409398227,2308629782568744379888528384419723834824148,30506011840789337598627078824826326,4642603440866202925454912255031902557083092928650324342822040790424699294573249878000762761447760714288076247,281811994919364948582176132473665361369,265862476172014913714006429475520648667,5137999136997509149593126450000812747398782527365013488611814523356605508806027710343224917447739382868219357,455767690506018993347859936,35374384433056663080494796507846113,395342744586807222222274980786627638293801783928147931176825395335501495932388,3149720345955175855278603631675245290297172192452837812796129452653432605120140774,29856964820279730161315023364265448,29856964820279139865504664390112745,42090488930283594953466891878406658026690826464174190498732525456809568637436274208525721230600830437186152699371,5137999136997509149593126450000812747398782527365013488614810236426949296561882852959387417499821910650263021,315254081778503087117505253499173263803682842559972248928368385470843093927917417904569312307246470116179126505707003,1825395118548363609900699243805273894840208283245484495964915843014443191531116769595817072127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5277657771911405397173362981906280359623000179813091436351078755416926860138995395602422275247001333029558361053879992929725545149525833068383931464865898414838854948980169659521596744471434873534433742214955149779294752243127615460482190868156484033538586842189238693910576874696163472949750259571211395025871945700494337149547103165082604191066413101049276263669237155704855500047774697537758228091216442586350337333188063587774955719426909092574812109074226072170054584193668780664323728878069749624218486301136789514072010463367514006173416167988852962961909450674956352610080854799257198778282388802416064898900905092694707144924461198498281613376596592521202755432137166287466914804194276315150308711890747226463638671377236153624246336510880534078590577688085186293853507938806575837574518296080918033219679911994023114363259615863761237856110771180100805473738770058945323494654327146631875507870504143894772389158498325265999143987656982925015825845731209003420501426662363907707642722834378791592656170981740788653785085141427133334472978910601487328706743299290088448517708090910017105555116192439857122225482370206352099328937361974560166540040654985941438378267045384487093126712523276999897942206569747218369542236080651126768226530836535332822632322493215379289582704036921564981387137146225607783927801820161140274930101254670722797772064921642229742192019236297141829229523857991084902488844818479887843564785564193981175443864441147407997212064024154542004549611236694964840102129543775519894985297183046339330761062797054864662537609998476550286797350604453699294597104336043964292431262107507954354494912726601237628647001876759045245867193011489639573842366391310519518298924763734802132590869702819899345118038584056273155664104692374326866102774365367871906912292497171336854103970970621822976797161809697469326949920496582745730458307995860878505386292276982707175896045876953537315281722262405623582865765812000228905208264666718945828923324518527105183643781085507316685350049942674465493172800166556523859528649538953393095653694420093741039160852865943744819500888023769402863519656923132498670743637382523592380878947018135613185049719190623186814110889189117363573704281150098091816801031050789604714005146009608688794865769451240522511567024407244149841145657055305937547801051638771216875053655250687721272046905952679911153781413419096750498973463793765403251011868386894576557070390609285680119871102269885911622410235450101375800241764396120121112462567116887695160322112783769456728499081268416381007611212353813595450437069299255316440105686921229559586292950278081002689613762890043239795738711481405869497610549188380205786721077207131071411642201760741404669480426118479780934737553428098075921234898291686114365794120565145410802357466656135964537243348963393432659993028745612073485195708242327907188207323878963930643379485628964315839686748125815345302133704930265708251988866906301567952400371175491627904019122859677984990268475015916582773131752272765239284676076080824789145419200844146311144413368582494378339957218520738600796312663472062932337252096148061626216292365718228982432376108644255099758435997319630708529547705574861256097343486878134267396825914420771893128199604941671756052798571222952162583773236402875873423720289718513414597517244275485280107756269829286809911756596917104951774792471161092874638991011693765486842470956227522884603717545061139689472987991215004629484964337361090267878)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4152116482333012315984299498422194794631201527742987324631148590077515,233962301564954213651421278132237014671,36347989616469661018706706166716050,29857420400348812579478538015905432,30506011848043777960030392468412085,2552298231689451298964661648788028730239658862588487178100159907415940330525678861730584321351065671580429642780014384901,206045106109543777467506034965490145131,30506011840789485172573072236779379,233962301564951795799818071074105235317,281815159173355286373839906644562286455,2177945402286097666895687446139895498151800,157130338172143902267518732275659071711016882804602,30506011848043777960050183677712251,281815159004980933183323050765439997820,34401264537855543892709500912965501,30506011845625926320820924791428992,3723877189607710771739761481601,1125555034958903081459006427133241683011721240740108164,10055264656552913113845759097748453879758866582400777873896684242335031141937013509467195222169096201922156421,40242806535669791036232736749164422,8377986850085375325540253813672047873220909346954255768170224694333021283533387683931353191126919,839355314675683139612263095863638756676611292761683964723706358737180688580084294532857337736,30505942510102213065038216379013002,249905005610828589575067463879359109004,59609691872656952713530775057349355097988280792021549733555057740474414316237607470807858190137956238,204715715923878001794837172006498736015,34400789148326948359692400328972176,253903155390880393487528398838243989434,976639171861986344312236373904100978104578072719572389413759262479719009376138808154956130789537757009892,28559851264043978941089957041674213,36186334458006691509619543880734694,717525161574549329067330228589518008473068374864370425005232396263,568963797548903444366441312624232183634452379492360447192932048945983364096245960048469664742051917436906,281812643986184034713948628240204830699,281812644075325390720066467934923659246,904040344814216246511890287541567807235314452946589679,22829086803501555451589794673684679291664683886600561517451623134284260529334128842751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 39436621454062509380144261935120297084966400287521723833970148107371433284353906602645651108395149710392338222716531824545884969737573570165682537114071927043979452594070647206262574592542392099219106048585862424726797896767335803733225301523775334209284443747888838870385600290619328857881213176244737508279968510721485636247489268575168877249936219872390548635611328036243549676377664252698565498000222974266574656948111974384258915883786533228430550031697429490764031634886747382441548010626455202425459319496304557201344706257309127173292208072606314415760235623606226766695785453136290703010879318954009148914484872272939601871538692657589356574674294412597562565715261356833041158990197487084103065320093541561815096053390912119313472630085235670783403234353616135157261677754522624585915161526073284957425469769294305864775361940091501422783116783195967356367076404051923789791678380696268776823049170954516315163212789579961830036232494034343462969133515411982518577572807751439536830262443364457233831273956437017883384743270682979977351051461078897880934511840366574299292605917473789264205723672527915341620905814168871757235857107740309160602102488674530606757066127247414027698952851847570520634266540208550126187527146693836423303283185054267504413001886996385523659097720022396512812201900612744453627094376054501368457033814906214847993460700427953761189302982725018860362198734075343921609921706734231577983609250555646165946080244805611827510518451282396579750366345390081226606198085635107479651072981857158523674056915795493675391588164708111965294771451065191808403653919580039797275372148266147368426683907534556127093722449284893559641779339600018728453380418232273432921639640659495378857926576326150866409967755821169663210939979877535780017548456220317166356227401878816749501484358708419009043316205486746966198572486514270705434556466868452112648834437029269094189467139069669646067933299708595131083169687918602746450057188793272468408915656746296973987982922953186229496148101078704036594452586677872780521024346258255522898679364265361295534342573370623567094230481646270937071959798656840704628054713942696153663730175352492163307349989919216446487274396424075460882596827594918080641360341777149659586749100110096360219334299840689797759415506003299096808294609914824188319503458049718925132777391453308900146846155289273087289660773395468619073487035346682089373705419273045133261592283488032005058964450949203047457834224905504915406970947900764488898513976122636066335556435601049662666008535749511886381601460758009938033061439999561059512065447932160851346965431417341186794441474454175325404323709466416161423191984517018699481203427097805271992031954796571230626749793809949758815398271599422823465533920257852460861346378742529411872641375911108198162991398939423614425838843915794324737926156267795461711385963280765506012264895768737473227854119504165529102283638585722863132711386943238484252344957652063418334660306259294159688)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2308629781919647840565619933301245562067023,1305153123558599692064260925846475610854763935309633688,227315350190566762419493051415436925082,2177923469780758495919401224712934495099038,2896650335486922270927977336381814061734047,281815889647099267244372945263656179872,30830530399281401352353118770600098,66172145064436149133767283624419652680832142687600100760087954846001628631101372306788704212937611427,281815158995077412426246040418568640676,265862475835275876673440246468148992166,2373971975063193693958798697673589622708391,2341300879343272075559443289259857728182440,542081118675744856841650648834787445101984354623339748772155851448704622489094226021938691702345578322089,244591987909763624186083874248580307114,35537218121317955232211248051067052,30506011848043777960030401059362989,204715716399240931513455381269547980975,30505942506474107620828778805762226,33512654096736166991501651507169884746077238386987766743701471876837050803021391861940,33512654096736719158175925044615377315049672902866258351969389009001832264711499421882,233962301564954213651421278147269630139,4640293040842916436765879892340651283186076456225988020558290547786252140683634701152907518171516891733563989927739365569,200728924847805010294482207066382506178,265862476172035466043487901105787508933,54455112777958980425926,27422946905149826026989546490665160,37159692092101738334143883918809289,484814970777868088527395018,19148456740462739592814643741038795,32291636405231357677767748917237964,23853123972658047144816119916894413,203386325559850936588295129537867520206,36835133924361464179372770690439375,36672854840491326993900825301063888,4437086614293694133112160032978,44867007691916920606535989697026260,4437010451524300507314308258005,4437086614293658086721343985878,4912451969686361943163406817496,5137999136997509149593126450000812747398782527365013488614807678709859197981697510969208082323078270956345561,5137999136997509149593126450000812747398782527365013488614807678709859197981697510969208082287045075353737434,5137999136997509149593126450000812747398782527365013488614807678709859197981697510963162715319208981098141915,5137999136997509149593126450000812747398782527365013488584875394248010559580090494130511662210700859830180060,5137999136997509149593126450000812747398782527365013488614807678709859195987855517291834272967363281952184541,3723877189608053087104158898398,3723874771756449871246443419871,32453915507237153225034192329906400,5506652307472990087516710377697,5278687557543279717963870378211,5467009204911340248280034842852,5397655544949697129464526444773,5348137943378281918468561475814,5556111869978225804651614345447,5516497788721093635854842370280,5358043881839388128300522248425,5516500206867916803487610149098,5437269626206829298261298419947,5476883707463961467058070395116,5358072899601013922925197596909,5278658539781617894542712936686,953445742535163124794017376143769371363640922280480015292698220618648487820908764267037595888,281815159094115033715935707226313070833,3723874771756197669658719721716,3723877189607836898917606004981,3723877190198438934259764467958,34400957528725801118401359754041591,3723869935315211555790528485624,29856964820279730161315023095765241,5137999136997509149593126450000812747398782527365013488605828212650098130452903157991589808835837105161902330,19797969284462789248651317559695611,265862475855098636879760462186579237116,20446610168748161147707222080231677,16714646801676253789700927842097406,14604246111041340344061289684146431,22124647872710854139793449264175849685822740736,17200394569324154420698355453008129,17850501382577995330064111815104770,19983776327666737325172204517606521071232882947,929001310454832169174605548529179728788888681813525711493577658932209093932780510747210291460,7677128331113706462880980075359686662026821892021824681986281394212400560457649098488105650362629,7677128321166452399448799551370804151610126633947418107427161820909397691327872510535230613362950,30505982130228099313362727255841032,265862476172011286936547585587996530953,7276549270492228409198152020886112142171862843756725520033691448323266412902686620706142243264779,150928844989036553394220451407833485770142784888125462104495055415700088319108683583496912753863956751,18057492934917644392106549679279769605275919799256459829623935185357004988023519130663904151607568,163707363317855402327695093332853109212567240612113,18323709077175825381045414513017706274886894816079732781194032248697567202890569554489127031281938,1287211731688832716795413882423629771671471279035390228,48259612376319240822281564745669242006962971945448575771970618488517040407,46934477077735452575094091620112053120092359022791861553379413837547575576,55635704398676391729433,27422946905149825990960749471701274,43893452080509369971880380652951835,44867007741484650152229848714680604,44866938387828230500183354170775837,44461359499843887198057044671306014,112904457067623643874939648545835020844904446990621823093471724370166396173032947926440223,924910825681731555235537882176699307317375448406922942483208988807754036080836688527281887521,10794834846150292915268020629002363706244438306,16772077008469367557939073700137227937635113252,3793058794840276218203144656747164755479094026890905162515737564221693464145081520996190652125965967021028399372965517605,2373971973440353332822661843203198518171943,114098215208,200727545039833596032168960623320176937,147926982122848824183566830747345336169152702687414213603272376311739141272316009008412662192786643245,37402674907395443577681513712720176,4660955911744164777845528962703140477388912718096824892903753798629560324877391349247639235582479029170706737,41945746405877330293529838219368754,2204283806078366514408403301018415291123390072521655913084903412002594796148263238507432515892,289792231147764012817697478380000778549,4660951425692828062377720252380365656108215323178961278147864721375156012017289442487192024727900544313694529,289786876145961771415217476801295685956,4660951425692828078671024366619624648891567431290740757456794116405491316074763533537518082445369822389836101,1878262562953481126623577828543922843138919748372234537555809223838531045520106878243462191512,568963797081644042623981758118139784404931555374664639457235234447861305783950260309011398593181003127200,1878262562953481126624350864581268217453521134790676218503609745175667587285235017966244338086,27988004158984507722284816684176145978115122741995975442582750180714642618313202997681,4660951425692828078669034830692156479834226988226463670304134803335042349243802337760480440261510499842234802,1032591779732478683943277764115260592949456526970538880224913878042420162867289088407244558561615756237235,2896563935017990779398043879188531699063220,147926181029935610917649049240744213082385783679810622544634260572791212467290264979500784653378787767,15386828770002414448047829442325138006519241100575025362606529533418781055575866166983498096187832,4660951425692828062377720738195806206813068082437334747025513034283640278807722879040377858683787023826917817,4660951425692828111272552777561224301610030786038387521161549946978243111236699700697900619057125324688038330,4660955911744164777845529326953557769713113515495932422313548794080842647153551583962466061627032505147300283,4660955911744164777845527748386865342256554698576067033612561978018791035360536920970036989596467071721511356,568963797548944186579151879632958559683691975187808696178825324337446826427407361110030237692028967295421,568964344695373356694775173132737480678025831386839001100161426084323680137878993107236129511411049142718,4660951429520617016252373849199758981544210827080018257209724675498528055329168266220971169788957182704851391,4660951429520617016252374335015199532249063586338391726087372988407012322119601702774157003744843662218074560,4660951425692828062374736312961906936255283029690080353107261984470371925712646658625833067745825344060496321,566442021587249914324365326574220113091687208636152224464922730779168595035402155130123265467351997527212734202091970,4640293040842916436765880292862664950072730738327779275610224573725967703280020301230842670229968051200827159707331434947,4660951425692828103118440386302333696290048783091267144524812572752792732289251944366279462632038972820396484,4660951425692828111264594634444221602471009210337084975960489327362066021687891651161405197652782188075260357,4660951427880178972664120866679809052734603730293590187707194413936517112635976103659114351014701538025249222,568963797081644042623981758118139784350998498003904790219563964520361585632636109577005184992066993756615,568963797081644042623981758119949367177449080210246972247611925109859074305311563779574574828330024016328,4640293040842916436765880292862667934012149197047632207903713454651008306016925085317147313013829410157809234907584633289,568963797415412404258473647705889407917080417974562840037235871235746547691328958147943989928294902503882,568963797415436848690189661538924629265341330512495457657959862470754181376721210723541149968769103272395,4660951425692828029780171398664490409391530466401387805068893355352572333976431553255329245941429551440697804,4660951426239740929073877619731556370219254615390724660086887354261122749247708335683396625570437979028167117,4660951426239740929079845498568473809925119202368486510168092828070690921856993903406114539534588379534563790,610769278558225063692659079303643550744718281454732876316010007848687112605917150736439294055466683341282011403885007,4035078225666132097439399478158546750456462841399030889404596873826927195688779364072839082133300475400364613155481033168,492563259969041623048085075503269866657015286005715863527490272577616590919621976848326926915359876563491127361116625,4640293041143805107194849520990332197735843915243578214160820455964546553263073345764080909885948609807663356574611642834,566442021587281271571108357186902026874887913131560992517816304302123935967548157188312303739530776436587558850370003,4640293040842916436765880059239085880162608935092133095608950919980201173258028372359471457458546902900249076146106374612,2562258202162231006438951195063884792035512890739751035111697122715509775205249581671650138184753205593379107894037963538170174872021,566442021623999646874371279414283412386117201984931866551334327937173901137951213406999398301211722564269752530868694,4640293041143805107194849520990332197735843915242473894285667910344742827818726760971554515934891883760375672683205073367,60127351070435823462000481458698549043522739464240656428659515411081876823611063626858205929392952555824822196696,4599945386497735098096794706658134992751340040488099392502642475843009139707650587430924454518948083292622968804595571161,20991079307321330934409222705219781924679675808852744419847813009108208392178383098730697048617745913031296908299490048448986,492563259969010265800908192895270988457894683337015651128364827664096716254685363350991809263576223834865818870585819,610769579226742023794915014056172272649826425018059320294147091980908200621814664905621202211130636901633826119326172,5003421929948979721770263177655451947500843388752507911657159360243052998072317874738646264377626017124970488494293096925,38182514099434170886246352443765215734449717685020380241270366999845066981082519636059225088767432171811248380382,37682752606190798775883286299469314296136160001741768952375785776126305031031783160553568034649270270931688091166598339074527,4640293041143805107194849721239119799260582598495611779974667535273332401491828727593009892051852534652409312536153922016,311421651555557087659738877451111889300479336887779339483250207126791047214376097524563977382738716453866365800178742620269418977,689573290950993861953713607670279611806965526482984998682872787727025311191433679819272340647020982220612745272859106,4640293040843081573146541414936987058808225061471937333868304976536269827896533388113168220648154586508436487992024078819,311421651555557087659738877451111889300481823503961388416460984026513249417328157510233179843424465238871680538228746243706821092,4035078225666132097437211660049983116039420212383623289208648984271690456450311136573916780695429462970926004626742417893,5124467356060831217445008707301629524487647121372221858595355117076263945916271149690425171752674712926455073123302742502,4640293040842898088776952372290577534061168829285316612295040842506218907586963976672725807455249315806869416568969861607,4640293040842916436765880292858590878120061766155242384233405817403864766492688428729570389331259288601300486294964640232,4640293040843008176710519895743502229288069731601306372013353343472238423261783973303621568960632810066237893780248304105,5497680695676460304425072205392900128392765379209380387818458068695439166667515539424514852223804878031465278761255148010,4640293040842916436765880292862667436688912787260990052509946775928919763265689503691528419014973365938877163330768837099,4650379954429120031488511644338289348431054112493016918629193964403100659042465800695130098157251147667197291716742846956,37682752606188694334918329576889645527338984362741879577145512581314105423614399038379464125018193531363305748317415632116205,50909882973486817316656515016136129892672529082310651361657815459330267633,10129093363857119491080892857455445833370939475993976327996188970064848450424414210645690857601207549127301618,24989711416489013764852949767592436,2052702877929124645903210152585007542147575,281815159004974887521045105129060309497,30506001937268728167679700815878650,5538028350021403112511204152023211167530159975982392044989831082465937448043673568037960004349741178322329107054624610811,4437010450491282843585693620732,2510225819268896129282281751082612686068223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 122826055761298495471743314915157843873751152429141451640693178347381594662486161968153854175966106829425921863280347264672258893972659369865924258936832628744065963222808200628707149491820769229538282584720558000598453142449466602559183428375974291551014576427621644815100004442642042571126528439393991021901126040446289240958904170282088439187436419000050804787554885104431775521448767239367882141588507502020827398676712697221886018449755889173993125710877118927000405391801786859805231033754609931465678253759476487312269424761942995097240019414928933387551250669603474533333120238197309276724418651314537745202772359475891865912502858251057262245449343545963298618335287177736454264116174909432351160994069411887080515016414672729479276078833107831170687163339338280810791318134502670679510029770257020280826526524727865222185719808297484241553876099212228681579090542613568233804148483785284861782507301293809884398718474044706872369243300820203199298162131391624806854595893074585371988607311474483832546528185834576470151995581958170718038575338148308176655133774243325813152232896384999187489822853660994942835565160177178071353372564941805609332035642439169079746387795435580632621923218977848154417794880663012630832500356174217353289216930320812390756772350900755657447344880268300910115184758643612734474183120048112662207528403938931758534673559144830361371999198824136199677883392343142901898880743700737013360877526702676937535981397234339553807087660945173748953880181146194255027606230123329605528134558771188228907296871715489024933489563153036227857989447349501774047453058716539820295091282526111835846171163825521483256016047776954093935650047743082279387243364568732075755256915484915234223278651904064493061484448394415680336873215840267478268150425669942231299086163437903537209525298176367676200491656642657617559196947188587418097551454021513351655626174677106156527722247364641405042563650834669668063210434692628815036664170558054020641941178418012635022673084852642207355558444371961107655143672901297964340245976357437450250715744589747630001680793743157227243713145638166200265484284913515424136160149061109317121216468024512887156441258229449389796968084100804699105061005946914037796375462447264807976731567782859409455841146360076136679352996508230457399310040378801310825046608143037957756356216620627252727826144681743313936509663614619576965853216619671421699946257066162399652003511427823613065123594039017876173994356402125307512692776448346558204469284573081649357249402667458488907483377569649190786704573406634545789878940514398842893347376434994204665489618277941001917593287900610541508167358074942304216641246956858190287990999767364533709310353317051381739132045529210775460902964164085265798137666022693645399084647116091762458357427483648624432793514367146731572131470598378099891435938506243512900055165962926997645935533900400762928172777428142599603829375430208235041761244322402497866438026089735902496693092026917246003035366205868993997542662964443621507118046896623046955369030348452960765478549157977865128646507990739766047129456258513195246509341093630557037575663965827393696172809985000924984903237092463793201297847199609452965441396262121468813655073566058850793230371014651470926478365241861600358630138087005852143981355264099271953825595968433956286348026089752230477340930976122502521064253551753165228951566170613411810356215870044934295774701578230252446256880015233593519001680662631997431175685931605691497708474994065368551166274683067584179257341463241456410713237853854254180344754445280546971007489804919837964380117016973313272421933427149590453829502221)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [45367528243375334297729860073991168555986547042017419627036973607423438722233993311858918597637554231038036485547155867671051,5538028350021403112512571183726200549982892789874340558343176813360245705816439674666966224974240788274343802790264019468,30506011848043777960030401059265043,46359112196560707196157733036307339793994241082562480650232131081513687916274564990188561447664960978990527209943659651897877,36997412991305459100454209546623561,253903155390880393487528392232583797341,30830530399284353119661683441015452,18724988864744585026770568517545898308909814453190903082854660718657565489879702108999154343090962,27422996422752135257797150006942578,303082807224774321836418643356385811316,5003424393025470658926303357104575998786253561163701727709322112283014549759683554069149010672659951251356712284985596801,36997412993723310739679069849525125,30505942508893287263437985714707335,303082807244587407241656753489784871835,3941850151993125098955074542498,171950055512108592645881276804712593290459449284108515869734455787732053785885477456499419080530361731366820140362427506744344426183017995172,2069001871613459173593639282693170227157925,2994112061282771886218100463960146827026910170455804123713004725012018701848288172,40988052627664655637933237447501351489255292203432273817960360432232175953433934992214576817265664835460047201829674842954669,138253991913213185178547718289151761327,566724052439606943920292744104731306725669887033427431094770462761253165096110888233885334305192066685872,30173795688840550586773669488251907167115922624963876918692486591991322666617727884213,156867321842132405853503949265734343607,38182514079275647854125134655664643665956623211428613166013093136344570129752591043188053381335190617456841431992,312791155502564727900130147739321499886359735977020940699516502275944872123179552763523996269225872175477789208714169,312791155502564727900530669752988386540641837768275992633542441991507468508779630698676054720385339438647568800783290,312791155502564727900530669755972325959100557621208286122423367032110205413563717003318838581744296420722769053981627,312791456391235156869758797420236049653818753567214543229424680570357451561824163936915710700943946274844436080991164,38182514110632894597155747337578426866661118620196666059586616091685502275754649232226325560114099992281489710013,312791155502564727900297046173918476418838602122095991359888696224977446516850759327463283299237038860564007575722942,312758637222158617627142438226301175334601665287230502111085188332408775911957948350036932031215968292996832503290416035860159423,38182550829008197860077974718963938095949971991070699577610251141650672678810867919320887241060227674475170208704,312791456391235156869758797420236049653818752462894668076879060766632007215239371410521759644217898987160544674421697,312791456391235156869959046207837574392502005600780357076503989356205680317205992865897876604868791020800397623270338,37848016598387609428690755355418699707595024284313951409238600734943310424001187066851697215228679257001287911739924632673219,312791155667701108561652744075097122034964981926334250713945252293632085021866513024226472906920647047975853493427140,37848016598387609428690755355418699710081640466362884620015500457145513376061172736054157900977464262316025961743548070075333,312791155484216738972610097665572374978732795305612677449811222242711775452455072581813280001649945480904430439209926,312791155502564727900530665678916433871669665231384615814786119888570681176907129426395156011622739911974156433988551,312791155594304672540133550590267601879635111295372395762312188262227450272451703477574785385144204849381641717652424,312791155502564727900530669755475002722690770979052892355744644943567454177982091384424839725700077488651192238185417,45945952216068154637409067672885450538012352199883479484446657232400680169445849730124133565245133385327765502561276620020683,3683312004177636126813821502958950676128110097661940902513857397522191278894750669,3733729920869101309270247447502,844452400269340679350322470849721345251931705745717311400346712096904295744777486061194492345820542933970,5124467356060831217440360699370777027544967678326828553333399474944145744688722040926009324395301665726337086564235058132,45367528243377589008730861990063891909019497935192719280153806666604105295020324319490544159455193556036144869642835798891478,29938936276056856999527197572897753,2373971310124390039708249346681830655826907,312791155337426106947753660938412045352907818748857941418257275568360218908831108134846297891391546294513307503139804,10986197245151263595424654705681355498632592813104282475486,312791155502564727900130147741808116068408669187797840421718705228004857792382013449272781274540610225481412646116320,5447246127745075371033354132912583994934524859281334163862965662475019544052845569642089658571793711633961384479251602402,11539956792213503757861961656331372970669480600898066659394416586472713367026013848162950151731434679750411843379411806109386587133549539,24989711411647997950219589423766502,783580255564612586038953648150406165109417118797820528579449868691929742569275261479418424084631964727089351265733631409478925687200394504149994,25151990495518135063633940775214059,30506011840787713978833449515785196,40567315194272303165123300609858541,103857689066296004630471642159455221475751278154542705082178542,627197160278016253612442193603615499950528712883915111756721953289055055875818688737488376668388636236783,2308629783948037376709519607059730924837873,17201266128686773403024485774695411,4660951425692828107193009176540492599036827812292693581588123155633752818244092994098832786929653617260600309,279012421657768266415416360673325395942042421127036133323562543115393764164401152962075645,5137999136997509149593126450000812747398782527365013488611814523356605508140602366539347198300958187912961022,30506001942105612253929518284971007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1136755277739744209457476023118172649089568071613296390863842266300091730832611006273812197256841881096285040334233908200492998304956960100053053619130955457664483101014989974059412666226409089396440457359937901337035211528040444318174553439008606630132292741623556466591040305740286942259472770870324698610140441483862051078540610074558302671174177893285756792049429810377106882616358796059991881882105493400963196441591359443010118978119209462893719340941839382898242292451563495342968984899383577167805663858168698323285578726594309619644983131716729719228915061268966566929683166961523585812741002551234637448110066416334672502080468069442826407771762757089075292067236868768438667096519313250978149297140968257919606635904997648361830868999341252557416774608378880572405370814601176829200007676754993576897679485057366765697917876797212008088036608787590881640984384945225196109161230906995974398523364846770765624460639097832394313229319662633867131860098774376183995491743965622888502059401270313562213021859994532594882205790216022680691112684424745201236639793285196735338846499436633590029621205564384611276454600009285249442307763414854516988186266696654862894716814432218128707328758403914549206550692350871363645366268645623591608402470456664243134391842196427108167961753416899530064283615997341794999902265684915892989901930889828741936835217735636294266162126906231404271820682066229756288168268129890571542648693716722004602886268924110767312543159929954944278791410940031887357628786484588777998797351680222229303595684596951230483260772508866705348904204198736892418337263638311173988153962702175620917946048495786438145923111316812925858884930528385876952352975268987495496261364911356984109129742770360024299750720621673714919846603777160036160886594249943977514693129631139596566441172873248568190208899728063640240423979625913651342936119629957231092796631671653351482308640866993788050413847407966460508868555454314330601917421456271572455202067839807612397506618404573495572979335998923149076389360181825608690253987963255267001047076960391059167784137904180582319806181575498414840226563847290667548798804063707154452486051581969594810018404763448153358608950175350404568521721602224783340945344464054786789987127990384805109352797744665489025082555780822626553450268435936183879530262175564147572415529545477791188803630786837573775848138477194711305181166755988124733797100528707442336986905638940405205018802144709257831817207104161785895175155698913999638720089573825690382831176750746856357232881858740900418564308148923105038674164318335225853324257667080774289005596592115589825839380363936300415783915416600277681008584004783179944930299296396558664886485289006405859835543066121223399412215573508736154550213940352939488548273198839917829614190700808545243650391708921013395144341804284760410826502003969011463764671496845593192759683831970948955164106486153597602568177002005460726560437463530534241304923271108944235558351298302370840319859928445359719462433760790471813128090090969522110797065108128147640978780064341136372162794867340082440223584864438672)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723877190198438932060203424769,281815158995071367797147947480680504328,627197160278016253612442193603614837328952945234986998121559390058179383317944624821697656027203735133193,924910825681731555235537882181635820989339066533387850030881040322702243677737428117327715338,5003424393025470658926303357104579978404209924152939924702043476381038241771230982857776991239425592748954919760419724299,30506011848043777617684252483951628,167499928754901619341197543169636211728,281812644075325389539402783025867791378,23853926181988661291393373482097687,36672854840491326993900829864467480,544820047530921246336941688427400880280833057664113696,36347989615260735199092076455140386,11330145295695090796410666288185233365271649318,203386325648982618826492602999812234282,4605846981698897707679850781696680015334121461138767139349510469109764258341424093383706194687166300484279342,3723878398533656491556548156463,103857689066296004630471642159455290829407697806589199626083378,272548494638750972945729196521028992466411525321769740710077901440052066397357753997204535,36347989616469513300632329734069305,289791500822561956476607513468725763134,8220862245879584938913521992139600820445811792640799873690505708398370795332329735746582364475236064820730956,204715715834702797636837746145348459600,30506001937269171051664865461279826,29938936276057447385418354583805013,1655301149383877421297759991084138260515146744354413654,203391599669690787708135267567518456920,18418567331989838239479334831397980,85175122058659227370462031915874549440710207488645507748994146,38182532481019269939456988989164659026333308982178450996927529971616615497436095180422198964154757545335325826148,281815158995067740428888890052562918503,7576950971890518211549747715006292805906524168430837734103276749895470855177823755116230748937320,38182532481022004103081063717774171121828736934506396769393954865009047639972114835944106706060013360676442578028,37848016598387609336950810715815839245648804654279406988152912408946169674999914245361520758891606818666343272397564048153711,6344158338535779336490797638246907626233758608730963425149926165000543731280556601454633240030961690618602443328769709841880233674377728620444621940,49584747674903029069469037871226430893833584868105289990561823139486506104,348268039251119611297962568813996481658,172477532835062244841273566764274415806097544977534,1840322814336989907574026452459494184164479,249904843351555391124128105038241078400,5159885216146521040646447733889,253903155390880393044806541060623801475,12583329498517733165430683679221289946788220864436240759346263297830815218634018474591619283164294,27586176862373367884155653055978631,625545331550394435722700280681426828208373602738261777129096871044639601522781483528394087908122020121358919916428426,610769278594943439816141023325152216947486242824219903863486857786440510495265798866732663846992594130680659356785805,34400957528725801118401325931142286,1211826586553325595586284348526339503867419725231408100087465601866240538093888174868118154092599294041232,316820165094392358775645489875846620131755968326321255221680823624719981935968667871904643240554422218767027198240163106293652627,28559851264043388645290593989172372,249905249059177049409469889520141606037,460617562613519507898080408,4446984094996231338632289557657,44461359549411616743750903688961178,373574903601266207319235739,250574081778457597195904783995239505052,610769579226742023794714765271554687329601891733105924783403088431937264424632129754887869111838701850069173423676574,2069001871613459173593639282677774916885664,3723869935167637605399876246689,561516770812700604422663592947367523334789336321950673872914513702844146605730738023492380293382587351365653815729314,3723878398533656487157964774564,19983776307063703390506008487597511636887542949,312791306084509859344031653799236886743722467182073277016119057704314274574959866824516790027339258570095608964684966,18323709090106654493938877813218622553311122532575966344175038986040222908618661724619744976837799,171958756330810543266843704764478609639445676294573598101004255966954404546101188540870181777639098937883753146221237432133721257,150107824866161174312914839286746517366194858246013764468611252048396197748462619264689524370070576298,2204283805531990888469917026782263296979915174695494076621119845287666978449768889397077875884,4152116482333012315984299498422194794631201527742987324600361727138990,63734492263635002801459046415224454804808132487255185937751684281456794918510756336082616786853624459616743595183,95651886665602122319147685058441716577005993970307825398069431081344446488419102851560007091624101430846055297813039566686929544385912741040,2060145019191591904061881326769,449624593376138801074954590559593151387193314749334938557225836250332383419570,37765384602287475409744758645071131771757164872269007089836624494824331660557437153759553823941844058951571736684155187076275,87588520700018228645897998331171190035591585080974305145953460,312791155337426105307115340041067926289625172925838568737194274194574371465137674917063867345950287782284607782755510,35038528731028451527801282371643767087299553958409732426420152720981559977928699573066925666298160931167993333167744805346488,38182514079275647854121057599590282808924903022197138101071444472903872796379860127690668809685549561502685568186,21294430418506025786934206514259845263562551551954648928951484,43811946043037579180002533047442621,949715208531297546967156264335657157225793611459871651511989634669264041095648334720425513297676553690302,973816102298411635780739434163956969947736401972171549515004045937865717693095627405761453250,44217762628805878349397486129552579,135890695106181241402712208885465806238057652132670761265422445983046459596578931112688396268395306185,13045727514478734424337981042334009654467327545787353734346,282480259840127418054408643319870987470,1861966275142864532531254163903107438869876172651428601286098379833353203531123800182176095445,364891909048585995331683781792820894934,343615579006593158382684746884321713367,303081428020920063711476432574995504346,1644360053834075383029894745736218262576349,281815889340101017833975168745608584427,312791155484216738972376474083518525438470839806500382687276551435579016555742114905957724719142687920745668960951533,43893452080510107841643329035017454,31072737647331542779520161028072773676884738268291200158764827964180551120846291411702173314075796115250110604954314142653685,2562385145877157041592898863635486191315433310570345742577355481165868708448129680061995567154769659772545435739011259638,253903155390880392306702568941386439927,1372172710181703844851292310460895486811384,18824136287437137713595854646254842,200727544861498903604052904536343158014,522112960623697942949552508233518733694282930904852210401848326556314409386759527602020369972186631140414379916795135,2562385145877010250957866170268289564503386480918920619938035258685930346373745224867489465510190001922058772978153397504,14604573000963122890918333606108423,3683290293160728883789012586204862416685724215289917659874260991703283600084966664,1916619174338955504213559339847266297978121,7977501498092830379785599478800897417726131957403822403200964547009397340265775087882209656839434,3654609367805812279365150907661,289788985546274739647263435732494720271,171958756330814237204924616744990782834596755496325954845890170221874813188943489950017181841583251890735164052109584191413394705,289791501119667565757524818067067641107,309093158350985227134381192402712659587332325234729613668460366594094238976695997286366130172159101080547753120308501,2308629783298990353782503324453572732787990,13732542972362586809673598009838206413953821458638454594840,45037000258980209998253902419974783036072344700535279017394649209786235826615837638946323992417696588614240879534644188519705,1412935948984829909740118746747553524223932918770441498,29089025011917566897761720413243446867751470537534522080081493954398704690138872227454901185063711689859111652286660448722204,312791155594304672539899878115370520222715711199759711541377236920150847311191254335730967250592650510200569950477597,233962301564954213651403263748223278366,4912451969686253803995791793439,40242836260739172444785331632643361,4599945386497735098096794739984038094542116463636102292916081202146913306751800392746499927416327136832388457618332556579,4660951425692827997176156128677580283395826053897807757124734222400885565884094350887531457747135626785955290,10589745516062780170036994949004368426947545753918229894016949124252281994664038580185402349964301188019492921074833451981361015890047507694956420571,94535326041814376957577430540094462981778568839595316176804648495317043502025635114548093017815890163085370998662596078423367211222606912989,204715715527662235232439632857025093086,16950243382032016258489582540312572082906766818,3211666673355196745085684786210872366706302436,3044563282900834210340888706837288184381178798678580026454818252974733789694395868454688637197018114339591236457169091389457917124070,2562385145877010250961147413535286815141485807380847402554517427179145454650916015091761104119374336557359610518747323879,3723877189607836898926196858344,13738239137268529531071750836051649342720482795,1137509385371621685994350505732845928905020795051777517,204715715834702797046487874998929104367,356243407552692432836389369606797598193,51971345115384502219574731469683507213851026896871690826960827032647089717119286071839397609842493517643421404584256230300196723308324477934971230723575,7405826668990339655455143555888901741899178205972399234553,8077654426810992408098895256753844684411671237667201433722082825532705574809926446902194469346810,225985959965216787201858560815813762555,27586176753566502289896292148354557,134471621324560886053047330692977217708696526036479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 114204113982516947636471904729358164943982416799105651809747821978166829693160577763771843077783172928681458169561766957703523766964497748555459024737860169259884514606759812827201043166814422496368748432859185751773113823302223442071638415336798574507928739944962922977457817971335227766591371866127040980884243390395674948554678733194735676356947566940201310670069453740090547000549921588845298703314491011727571744258305116807264100075863294349129812241880158855824641306203756284576794839364567135944187974855348401512437172414468350878795710705725169652477257170449357645501664365629969091826999355210394120988236147828249689220628103906847712006720885812606934572665467860914427659971131314024043946627607747383622745415652988781266658268132064306465203282005240994707689069484865801541821912466347706725534927531157545563175612991855549269937279874736712788335411784616935718550840478475243571892166639332896299049919583188678695737477403066354758562417257140922102935348809698271618457649924038483299450222013359620869631256204551707782110471080595708011292653597020210615816727670530307943784601718541360749858236861517153111935100723354817402832016406580874144955472724247773606509351825621259185176026380049713554603220198709734605781302114014032809108710712168824174608113097135700138662080665019465244625990567997288097270672056454887623376607298976174933411629463236024136481066737212958577834177039829764589520557858244268925499166080308209389761913663659478888804294017269492639670025931166968399445394593212324877623998796793672134161569541487184038048946242889250657206133084109853842881397277969456317721856097646688264289047090022776289667881883139171693227904524319075587039785080998339388257890182724709300265539867678211853563944352418845709129603782200565897787174129330160964442593895143585683780569215102750343264169290282469905354736784774167836815030472312256932413891590894990462673185001207880445367254219989457763625513657215228974163083165839856820793707666930587750207663411112149547596767812531077657339699400212587394472981926347487563883747172765017643135920348929834597540459120113190507662629353925331079416402910570586571165921101496877778707132817499954972112237403975945345403337299767459699073426513952404043536630789509113337043573098085911337589221535768518460216341486361118133718258446581698695353875500439068390982760018589392137081239652511734634148723493915483610446272728652165269401329046942790343074799261729700605473513604105526981195029047358140435939156173131456100115520525652028785810964886270945044567033484679009057974281112268186813102266112320668885320132072119844580111662509241927658318997970701351629488911126432684355621877189103916308612885231725410617649798104759536999251779298135676890707858512493274921010538715129523914472216327650663554108998906165492558918012319165930738942188299266556540601205120183088816014345606698203628731427200267052553033463091997336283270578740938610179558532959871332503899227090019338703501465115181533112191657896453262928517306859559074078262282357461806037216011191846711609430435715731686700461868698429926126902328982666424305207313606272322069662955278056755049254962474176532621711383538766307751837126241689363590864185069745150237958360865435706378399442881832744678580876593451455058374550746655798838858903214042765080128544857241419276011842571011104695051622097058796906514407099678941594681054547013858454563832305239130699205296)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30505942506474107620833176582921728,7977501498092830379785599478800897417726131972371060671106741332333333712113229492178614829456897,281811183622982011441178835392545431069,289786876145964189709578563828674338336,289791501060241607873256039778228805237,30994037522091017821628415673835126,7009608242828814484513173037326670609512314117655899603949301991374803080291334772394941383037866093653892733,265862394982954168886102676221156925054,19808595709878881540433772993923568125019354016157856718173603951658528386945965917964874100851539738066804848053480748339941765867380403,875470296023690603337077613609163003635685504832145675377007271608,568964071288992016604906118912035847972934570750633229116856093341368438314084507120404108971721258802873,3773387536591478903402006683323,12775265998220678804257770508992953493184820728499219537597,362776219488812040853251250836181164894003098549064506851719891220569512222399,30830530399281401442425111318011584,24502874080243907596768945455210179,11539956789505240025177067732219411175215870316685135281099386687719563693578184802266033557446027524240482088401406027058222893782638291,362776219488812040853251271789730362314610222141525368862252270511289440673493,25802612836443725614847264191353793768942088346908464809348442875327920652972452224731,2373971972710176683570887388938277423292124,5516518345920857878089835912928,204715715884220399208252957143729348322,610769278558225062052054149495548993920812889665474410840666407678047771454975843935655111870623627302880731874828003,289791501119667565757524826864502841060,27259614505613022418036860621471432948923893476197569450287302182632098866876358598375,4716002118273135931316213534113065785594418889113683772190329728324329250623772503167003333814509897861144296,24487568622627189143082147351732081937617264362,225985959965216787201858560815813271275,353595011656118440685056017081438379756,627197160278016253612442193603614837328952945234986998118270922149415351511241509351423970521664836607727,3367464108536527704703445376754,7780066989109543024956331495507919414759859037685217140343747322243212096836466331347260203910873558710492916,289792231286413297217660088965549137653,2562387610756998405075696803107399760132866916912386423687104175017686011053226098753891402681693301846323224148671831798,30994037522089836995798518816284407,10397353755599938978332219474482140345034384629869191634680,18424713496382754767329775599385862479724800232368151486904853567274100337303762126392459453275899,568963797081644042624953122219692584831836777069674879793723780199737459199391323503713149329540955348732,536916069615400067003283112497623427781907015815713381284038971894275390043075488837037871015877226444632437698338701,315254232085235109345185224538802611154602168575135044523365949045105626647240198964816847852908162343141550332157887,42310144388955355023033936533211684469296246805367539543158088249194066148919080215807754011663186366951289765180294683533249,4398416442289357348890895257580531120389382273562324019478847257757903995233320430348680671988210677374204114410792296390,38182514079275646952895589509795376019909337628717542266957605266277811517511528940999624466152427679295220064255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 51595559764826129886336205245065133351470427789068125811894112698275380108711871935696080539175236655365519498061486155911380484585619771230817011966589412470795810379702537007224944050774813515324587862610318746275369715105721352468833509828929735070189380176044530348371771343171649573764451230114502111793354510595118284530456854433452932709357155197963068856540842900277016000895406678500369905595202806353256363587211593808252236806143096081451944021269578109798216656548721819228758925841359417947459665471634582704944150090322548374562468146137111214284984127855231994272348563263627444430605502072947162810252106681335991198149025530858506748500768811732182334934393310730206653531017721315145474762185473039169885013918424460443167256826736094336841302639024427322076538606514935297237203077688111750351753632589614333018938617982398258050348386587135027195917520769631290375947306784059360100094377652848690126229585527978802152034237803409183674137596249451303277218251778200673307106587035828713432961955165324553992246101889699690471284547369592366598318016959754403815671833256987417235092926295948029232579788541041751741734526776499253241072965230354021895966908129440252813909960363345485798396079457441049270590218323059864792478207381448335934485646551742436171722910006380057108322807838979400134783828245182418042975903714702693167204219365484812225269711087307880974480213146749654418566690621644052063872072424722940605360243949437420837155886560820900378789842522818677584982796689382547166276292505893084221893926739037196684955413271473238695530633037933186397237984834671554087324588545650566238930929030144917216992983215821211545911637139313031373328631954819261659698672750789174151431740627213766989529391201070124800787678123677002747383790166063318366662686398673537445003851733551940554815158747036570770171093207090774165848392290447627768810279467835397188271893177881994893953006252536926152533039187390461757567469184110062854477993320867066718227429537379530652234889627296563428904009799310218256742953680500311704706986971163274387494419999952038351162567440611045520756790796639401764063570523854071190260031887294039678944137028865859825196037140704995845041614415159053288365236941214389243472318787629860092123514373789835510651050420935184650573018106199009071934470412467755044165584655159098216229868830430072562554533632607703751221756358030955882609237326609713128643799155931510621168454220430163841988697414314069890317387737985038033514780769330029983241796598450212622034752825257835326149150699434048964545448422402341870667964250991470508755242966627831255725711170275135716118906668641675987736822669926142629939163015234573160826883897518211615042179804329037618161267990066793035033257978454497591070693746593900656099274528572930253804059477335597213089913929188803889226988603379912026747572280933935211813718315889438560378318329588466126495386910725451084758912364734)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [312791155337426099837853654581503088424666256576006908424443988998313526658721810151172611273362130676891011027935310,2562385144524194641235779707426153010566651094885550339512777470942409580984069074341773880431907274554311805273253191765,677146885642904924357192259893132209378143049615874895116343814502923872613515720424236183144517890297491706595797372426779136626748842364281741054356594880,4660951425692827997175658562503801113734636553764446205264985397432891619435008139102672673521777698723176810,38182514079275646952862994944334702977443987574977900967803306677661376424627066691502933303674213248383280325062,674797538627334732157231424709903599705575623358026454514000898297580450913761886853717739488824556998236543746417114,38182514079275646952862994944334702977443987574977900967803306679488342777718658558497138048755926746524876382684,21101032591829524895537947849761731559604769746699616736035310456243019668565816459186941110450388199985837459592335333261717890420960899774267611156336826275000926061867396070588127020599031921986749201959707904600316965921279]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 312089174550525489335404242431061704311882748836969278481927714673715808624588540722753947166397520380581169696109064292983168121663032585570237026279906678601366514930236042134182845560372623609199427134322596015975480542132393431379709440427093277655329945139688797713171295637496879138832690689423915351213026900268815776410783802207976645628778656718876336086970877553776822532548245940278274116560326630107782049796688813993245361077058209673030749505424106691419937774100545576915570921591069780218098592859871196380047955947133960319063697785055622397469501374937226482683196596473712562117741443919493533203835256341075423610621612953376470088092166007994949183592720330079318832732007398540656834823738334693081413430037369438341076719769546160211627548832041911639628326298680397315097873681597565424905768393874462456318882847756253410570908997290593616973638797955127298643547499078939976092595217734230231247038128813978634593733183165377010753950635296367366624660883195593680404537710236079112063603507958209772244397714266720101045673022496126854568842737331215112389750847757721633658526492628798107118291451329340540613704148901065542801824893271462799112205022463567191270494289965907080120262003763761958443359032710226192461011251247398531925104898147600515338167949907175882248602484349347377812260238145340840804709250686366939326550201129283239041634078256623208202007033983488558525705851410106943750072577279507395320330280671845342351141907859885958263806079941981702737536082627300691256419535074995355813136035155475309081545598204931091193171822227244454644873644448093726381227814301059509429420312695415458470958907745977600025514050073225199626401846399652746035283499759692403275014862760459997338839870244356887564697455876727281867656260004353718003313762802669031940994518398651571022861586684927848364329033795840663910891896283254856876027927329415522515791574945555109036370686758283920228087772275650151242389299197168490081982056850140930696470048608087599334427726840202582615955417501082027277888816564208219396430208941604983714525911221170539198575506433771950827397668774897492737003168473663091341293156771081757898143892308076406374840571973665354618548671595050398127075365210073750692315655505580248172540400183725180107439487006898295725718994046289720793839647126309271093781439429606545087005308548410791591127944657382882853862631539313415194131217520783088425201180140794635189701550724222891560822938463634046708997132418112541810886700545338223757005686303872961032074337368629612238684646619211789920648298484331348961326290550340003710845033474463208533903264637242491887899517872989906672590960661771031202777228851619743121702857175936065609661695765252196759696861961161725008509232862999736777446)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4660951429520950776456412197953196520928804660738528863622860059881405262109105189558405551843619160153236100,69453588510942876296872773207780735399345108177728149372683174772397907022718505810464466512069632657,30505962323187766345569868097266322,348932166708926524136348511668171514516,371650791369756597336280141271063368182529276634556423301113920290413791444423783700725641234809760308132298138679544217174385302,4716002118273402929695703647873365163307690083128009110255624309920572630824750280632725913883262768122012311,5124467356060794505784291662953433330071534576436056020613848686599331753784207552454715158486458853346235887291849613976,5124467356060794467707810459704712395636738515738283250012828586739750440824285053971027884627577979473458760743771021977,281811183622982011441178769421579330203,38182514079275647620473029620840821771492135214818145415348248747074993977988117700438902390108506112838785409692,568963797415404254620716491825346460045674376535112753199783746694127285358849042183898585715051174404765,42090488930283594953466891878406658026690826464174190498732504503991166549866066009859752610095473257297496613753,346278497435313939672508409063586046844,2836713455209229205919833761944804426294153,1851276984035055920757625059890407588078474,4660951425692828111269567623826490446403844115455050723344908859392405375539568056579298141963569344857351051,3763488853013401896058120709004,3723874771756197669667310642061,200602340649638467309850074452056441200032125428625,119765528136019415584461627404837854189617144024179782783733626633791911553932423043673423536623985556,44284206480567876080719145368997675346351133177478433116197004535608648597,44284206480567876080719149388350185458319464469027080268701792204482945942,492563259969010265800908225496798428065052746319429362353896339638940705945726325228438302274928025970555394185077655,60127351070435823462028999962367231848730497703858641668226381496087340300929281387089374437202036311351206454168,60127351070435823462024925890536009333239097087038040538390802985763387020952119785824312456559368298078687830937,7339764534965310481201230646813787725039396907253127265782459800785168185792602308083079405214137640456135578,118874035925099076633391044209467403558073291256330483068867615110714911302298866385691547,4035078225666132097441313322542731885890288780847758740699414229202359269903114195804371106914738872981753984426350584732,4035078225666132097441313322542731885890251724664221428601793866041221967693513985025870658897748265031258323163593941917,4035078225666132097441313322542731885890288780847758767665942914582283888738749159554231182571814238984860784983355270046,4035078225666132097437211660049983116342984465208069590398928714471124538709547917577824074343028674016933235522803966879,4035078225666132097441313789859156211674114959036785257452851164901708529283075387329471323352669916793573368639617344417,492563259969010265800941624738666408298914157166519272864507507395883165413871379167998860010939564932751574551339938,492563259969010265800941624738666408298917776000753531549087246230831181165657046143467239722958924232838922983547811,4035078225666132097437211626675186675271701808860601604630431835400959702869996600923639199445667016790011266133083136932,492563259969010265800707944111150726374079936694217623056226629064371856813577532901544395296554657578094929412989861,4610032300083920338103608199584628775192921956684389845067958380766463414923526232900488556019674381015684984490267091878,4620119213670234027486697579821026321374596650474183446643423357212961275591703938382478784614483410082088585674600063911,227290805071150455520707348849016644624191978856142023172826014625348783591458183829791656,204715716399246984997026656185748169641,4035078225666132097441040183269773717598248171725110601386671274719297906792324983468519345894670702868118864839793812394,523346077309943452685534624816903606584132703471570398137328439654332009082946027286114740574360808376392162622940075,1677031144686099795063595677013812167091116,986041800147826221691759674896709556030948101470823583855277364273030287769731887590667723693,4415939601786595675776533492625022485228790704,1676255428841500322103798932101617597095948158484554673,519683671220457572427018643240511577910594426407568625845979042769701144325862373757271761327229917209522,1592402863396037503262206090412743334003972336822330291,6344158339280334743600431087607850001690799181746758497797645209860418812453731241949786922357895513707924744075995272546207476896810629031606199221,2024929152521211525838258981386296395921997543152764618242978340114786915302915081401419703223,21294430418506025786934206514259845258726553107556761010807736,13045140875029374798484305082774357634208591039483286791097,4035078225666132097441313322542731885890288780847758740697768724645038063860959226621813756409756137116120404563001975739,281816538773349146078086672142931600316,233962301564951795799655930492403622845,20717121950138849262476178569276560918699252940127685630571915898055885167957550438976449811163369901121375967002461624743033661806453706,366247485175121736795920089244238875508212579859975362304590327041474774080256556073476694718201933141708850461123573343410299852,253903155390880393487528398829653042125,344805285316883212046185059279164905788249858515114231612333110858954824787013736364187211983703263623411636122166222,24345789011257633330033397832780464593313289307160674081204024183940788338994478326737,5568289090780546026442146352827115708896910644063462202604608043719081754530816213924376522138816361158619546472658609106,171958756179494523038637563474140874034284661793823604103108291022434638122949229093309836340535234261000256268120069633738908628,199439550179862368828137526423318334884043069577279511640679000250339895970230052028163031,4035078225666132097441040183269773717598248171725110668781601428923933775333397793469923978472583551622649328008773608409,43893620448823244052956347889722330,315254232085235109345185244914633355192198725906946110441824329681865409281511677145309795772894399767124900831142875,312791155337426099838421103559710511948271191382458298271957159352328101108615828478738097022249027817463670498239452,315254232085235109345185253064767039165240974611822972527674764233421913122995750490297243606832424657016216772256733,38182550829012025649015548110971341876780904746207927257528588472165373240732045582266314213767851864553133548510,315254232121984841896092317287465749336163163103795568867372260858742007481536879294544818927477470624859263697265631,4697654129344748099821586207468585799128556615172355596119390885365299401649852442062223523037851102440694752,312791155337426099838421083187858778894180968771535267433735086317342795996861278965012211547756551693059008537666529,38483182627592176433738430730320014822962111900611502826022042065951715969961055376361342918750786847921567540194,315254232085235109345185240840561827504282428378493846845633926329243893948975135424332652453834183748186933506974691,315254232085284384550766817490287075018851158247089412805053861553986944593810419458080123306267267189541151539569636,4660951425692827997184113786157009938505090360243926841602493143188653279455539414479568863469588563867313125,4697654129344748099821585661033670691456109386947877785696363817702489606246823627941619103966065630587757542,312791456391266514116735370125077839783093916168494242551755328983380823358025249809981059922894592939114175261680615,312791155337426099838320962870616585375860447950260710993413048325995027531737208096807371660659502687975161307702248,38182514079275646952924112987060806748143047033688616906573372833346383522924157195162637784110802900430870389737,13070025969000541653738438386766624501671654856453500773354,281815159004974888111431009471082800108,11539956791536003961300711428162999025550479425143710175641407889861186453936230124295284459661055319931241746429318433188229042927674363,3061199301231065208406914174887429934410517498778225968773317132383037488620704648485258633123608311684046768985013923460223506424831]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 45153649317943415761007529899823320307719036430988662008470669419647537722374852065069154072038407585877789629888645018781698780432858795436710539702003417574402967892565381809790916007907446007722591163526156639524659896332138415249981972477077460158758262352104939599186012391267314560165808492958396181070067962538058586400311476679735440988480125875987857854196375994228418941331406029899480399557460552135032145988363754592410029617799158220666611405442422617378134653314871834130549690442626450422993339771220989587499237264734073148401613067869990982606410416657591188272668878959616913601011372302220111265874482348199871963045761785227219914910920186593204197330231949315437335479559230271455052968217856680475937120581445935353554988671746736176638407941757635320639695474742317232667222168244539607755423720809816036756636846851356662461050489566573242149078644989152279722567576533339326347830731144649071900067643882819643110487368478295234863789680136976696914327772411459947843149336358684343974862022813444556905184745078019267982752855678366721058077598131544307555513130826013572388872609834927309510670492548709745498911272160358599844856333911876745693049559003259640267072400995440708943308511303344331087525230120639477585873966561206312060859429536623323471570536260676416660156986126815270344797195314463633632535432745192894499276252520029165660024279081635518004058357048389789809497805396218392502709377308481563595832792360309818866490998900227323656086457413646337086421287527739651394234805808933906151907428099240928129447801548168399547662150728543366735236018810054790864030792897393542169823307093928190438028563220984190730325732780054591439254969608060297645851062536180576911236708993246704811082988523010828366140778214633592090590818592513400103275506293245008115265601476804031832983146044419655161097950207128962135881457918531440183899011951336315281062688941298085313667781085500466627005717258621762340317328608796472817002588393650051362373426951080991084656830627947417286961383567748965995458597123990327759430304708747171736549689818904650633021118253605394111621040832041123264881937855329620596449317059397652848939001920231386072315198123437199926240454575676929511406567888638273062954873656808873816052966820101642032560588117378637833498413560097502753356032390991536765214680214178277542226910634146951922068558570452722975596273784853840672252551884309054678917880820090500514399685442941586411543049553174463580254665029963949903108963738124999418607274213114499406458548325585919952161996387062631550090552603355407689595634082074112910867808506576924767987343468791071246794681460348899024379378867711069474730569421869715917847608208155617804057336856196756714553871260504794769472852728548145133452215771146988545602672246827269107982068523266947430445890506493127864820128786020393892736870979057658364750846628875792977655012764250541696967379974253148407268441038272942341709695678672942137126175330533203380222353924835982131971475500184355734560919348591500847917997182502070533757734116312294110854798459132096497105640017919771242120876171461160900)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11539956782058857585779362923862420824125045267896391033240165241329001132182920134405392417738019241746134438724492268745356819946382352,3089073583792623813037038555417765085044034415660093443669504111815845566607096834377682367651903441440997340900188027742714385769490,344805285316883209858800778267907342554651250394514968565616676896695636376502812752771093384319968563014749118374931,247183734438624453837678098313756884267821965716884765011049824785351096144717229951820821,610769278558225062052054149499030256575681396160562086577694153558750964510557277957738359708875743781968465503560726,28559851261625537006045940597924888,5497680695676295165802478322750828007333049890202060373003227515060637905377065186910492945828037698542993085493724423193,206045106109543777319895989802288391195,1365044731868317484069351657248773435774829307583800350,291097155236839750183870436328155040438689927764193215982745638054973094493462031312260983647717216204249966926997998396327961635,281811183622982011441178789212788630564,4660951425692827997183616462920600151310754795776134945480677875578274350144811287858855875199306045621118001,200727545039833596032168967220389946418,35122633420207622951417942052596948280424238036956321039194653873544973279502718312534565213033047758744175428789215403549748,7339764534965310481201230646813787724487216725033482165974821986416545744183530558094222617376199321642444000,38182514079275647820770710066083492552740574453655861814001724989902160017176911327974894133829504247640084292845,171958756209760191904382753605615037508895786396325674195914646183943724792815241527049585236954833831983603935864025772252570862,63885019202873956626648094845277502115835593026716366034656345156191574397120041478265347145914542622592102147312,7405826668992391340346961985551715038307922560545332503794,5070913132336810622118587704563,38633489352894623174704826703681238353810035450517741730871180636082425021878173373470190098443974004292878181620,4952060006904763897976054523125,38182514119592420478717362556423679397991795619809278628636385030380184565530930642149619124059106326424112440566,38182514119596248167485732827291331276889251457198646675140448152143929664092148059898218031924747474483902784759,4660951425692828111272551563244949166256776408943931648385511596297189461844210840440657098945644545110549752,4660951425692828111259619944900583442126948201406667409901514415970385653468091606461699024553613921047651577,4714346501600092891179363771642,38182514110632894597074256945492594338493265298987299306367660323501997236275532549376662810965871231514448078075,4660951430067429697453100062656982404745169967861911478255232299242939446056326201515342711498473462604866812,4660951427880178972657157369887408432607307866657817176109613007445155476716760904201917815308080941841360126,568963797615653039238301812049879744999069887279116302170719943876662436092182141475833637279703870055679,4660951428427258664470033707326870562941676179558362813659930196269459113853884245592286945214674354076493056,315254232085235109345185240840561402523226552817874551403422932297213810490057594279741234420311971467181503593686273,625545030881879713451542388336072077835410448933009617014743927370017274930731728133114941859309557370353490478605570,5336290078295863378943514580176430259027446934582898681990269410787946410342888598603021001646532446502320857338471359747,5527941436435419700382597050981213760514045825473525177766678225879750816542033917632371449360820425934753914127177065732,656327848222774820026475624662961098579571360790509680096870616025418214618174105623744611003593170075306117449229573,636626845124577580420336104612889291677031491155276956762896469323295353732425500318037477876150712254902803454076166,312791155337426105307148714838504190509662595140118794331808891270396319120707946240396830961776873293296598341756167,79967838809709166571178211018045850909199538444617631212048328521213690710267267874603094668869376485171426075912,20991059103942202757857432482341248147138356429364811485681696022003796575506082880726352415476843588944183500968063379023113,568963797081644042624831705413928476764904310700498409862058629772296700479313085228104467811715629819146,1408686130622419114257717499539369577302614874015516097456307102355679835921428133413236718179212018310562045981124658498772626679051,43962784309696056024912239681317605821888497044214711460096041831742465713476219299209379254902938642238769846983291320771852,312791155337426106947586782870194849802872300699683079259223897057926370431270908681546972613884412870971955309815053,312791155594304672539232312902448929531803671411832892518198122876698160822623794610984713881253727697438369149723918,5366550819054694338978544882973340554429748174342616145031255106291290531672072710950234572117868071131800488147748496655,610769278558225063692659079303643550744718281454732853278142662769887065735912412686704339781062649274794663292806416,568963797348654659748188051750502031727875872953778236876138347633282235114404675753253568526833609188625,3803079213181816456770372820019921190443799207712319617059911034179867522213652389328791385953061897207072665487913624850,625545331550389949671363581506922474899180132718724140910289496947493863654099462661130303982368075569060121027912979,24168796268959551529879274329775690136835877857727341020560763284771953715349666840826848884579513148244099304361436909547170648115225876,655096535529137492551091904659831610648162618938334598130592699425955602187902034479030267749046025755993237696390421,171958756179494520783412780705489450354323104738222179865271809160633989419585892813375994245086503749502438990922363364242990358,11539956782058857383999221756226515577263021047935108295357950474008146208948676023479437880131874916781367661162365988149886874749609239,20991059103942202244068942957213067670205457121365012521909223603002513625760981622924959166039975946307621525348551149856024,312791155337426099837853654581503088328323619386032405355348057705769874830879763462051394898279900178985716470097177,655096535529137492551091904659831610648162618938334598130592699425955602187902034479030267749046025755993237696390426,2950292513300726505112216233153831852108417558433009118699150346872962729832159225857384203944064917536408356786540497954216515577115,5295942423950755432230140843113883198491045281569942064602291764510882198257549709534580206989114302303475010789118682396,200602162134785855818984475857304608685577465373981,45615424231674984325361977847881025112048853092135500624588826436119695016686562877112176541349285826790305796003909307835678,102285092127,24345789011257743852339697134312576564829355840309543851602420797427765255719583491363,4045165139252739370323822823315914231504677200067369191259796659849507541827761882769535252276795127319976068151085475112,45615424231672880031207812493475697900409814282100485555039602044611279644856382001438292954914405856646813067708324391265577,7358112523893698312691879205501069941392061756635543626736032071298064403877707002063664706997374688772072751,538812179050728020780813718901583553782514171460560178,7358112523893397939514952827520733141464631663369427621412575667002290601151607002414726804420027709728597414,4045165139252409084117742912456776091211922442726276187754767133249931539783966891555925023429451112128915607908790674907,508648098941241319409202131723569510510919323313077017826538696959370805377654430980634240971513292764973041638243604681420801146317094492085318209781805269442241865215]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12340407524283082179878474309565345634973798559965298715228274412180308248359813389986320618590221547346777586100666113428887820982269541620924178961977759730766134907329131244172873256394509998254373555244351452361667872393347034331894375503282098026234510599754615214395552054144091871009600298643706030238036476467521184875509723381396736996357590753520655177268426414141660282010518541442151603636813411896216168028019607779891493886348179512913666853439856034819208871577811821769848282173520098167200216477287504689294230562998123198494599068869251426473529446562795079334682462819988544785586796815476485493514839717317614043647910761529343453288356246229253412623945810550817362031928644551096417631280416109207206410931629670897148296458523363546003562630214915264771237584051448454194565331214840386295492595374270177739010796850382986210423801846951660557037397386454352268130573404283533677650034253014517783857636911345542622271930192477208119020854118545610732036431204296349185416008679789427942369678171548685356016613010363188516186449875257232667792153183368610617486972878754560108255886239243224066220861684274546407320783957859243991100346089879649406039672528335258934111297902239105657473503958977562628734104073218969203537767381541149675553299430405575634322322507423921924136390983917106620165212190514144862226053399701758857482079797035396463833555631229320657222298346225359149273125392679129468718310472826742649298093108891034593458841867107883519906942963329943349213359400545135983839567335580140879577390019338180750710976857786995069316099977115464014761023014254922834175442390227953252183825489055284857332269123506063290831134630596610675957582132820625520457544697600615255381627531044265607082418642069180938502072659651989794156412767218529926575075513436622931318996021094084134070118134233820870441886510553548084182578344577043202983305356172718375045332644753696262397506151819964245566231732102737661625613154045403190968040442967798101117032548237055626625584670978922956259169995149148394074189385439504190672566117843608153247256198335695580568411615113157245312335748038901687245339601535215799388407797477066570242718074656774176851189822505860826539214061390639798733848350434124232304153898686368606686627753558371432160170563458372946666362391995029275406931290075393847203927876009072744948284085851484656090379174851207299148003783298108782465750614167395804205262652643802312401139439948859644856070428247327216342838799682832237686660096955640352086307047136031478223968383207732151476683025403332847205606701699422951256908154173003016734142503255996886062429559600053331389589017411161943447210687449860132198065961336168773611934840503495252690869719124195617765490370515283970442024188562083681509345040032007775016779787487941817524691437303752873026602599578606076764726387823617794865398198269545134763939483408238889603562904963918451276368561668230858589612677532379266637114044409149105234038538428947531570967227945486897262666204999453078538358850942001350981868388619354880956130065011299175583112584323248238232319566311802178756413880)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [898207095201810431309831227281153936262157797136484434050263597625697445865817965935373906360941760587403,898207095201810431310984835153407235483068658407768975122781703465626458994639104041089677082808675313534,35374671670205659435571497480660864,3733778290889762963962656630657,5497680695676295165802478322783422572550956020096913790272292979071702420414431478364577300609267412981604402187934476167,898207095201810431309831286570323674588372142598076024099649543093591027941942658119382684586184519296955,18217804213789270113516539160449680896451165275074841373010732391953162806023139616626699294056020168393070306682429942103256877532030975]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 535357289499332218611051153979615928003081956069709177077083769110064460801527252839848178024085849586743702770798617552450610492582972345392259818859221600478266162613976126252920128871293914666203343952166314584552521284974875949870406464725867692473497503993906698775880940887387761517606697013405721022385903071200789469123002685609083064334825397692663874136675367683400553089354449202714465508291168438868538184448310660079383052359255458762064773887349764842932146826852830364311663111346280940825167276206011139063119330524317984891624080439110856048222828834247735852810212909226378207958550437888323558052018606563648831697318877687779022615352078310025858079299633084458332791013706483991430055460843807471902567619281635580840006963728630044176670703281266916637520500671729049594882937653461442114338302581551198400991849482152565650660747541048690106050040802085663363733498540114897786916946214644855187686001527264910176968994868998421128843147282341070403212481036052115723169419396355369127141166459020262206882917876239369867748463562144651535456483991049893195246949037771810585205500563752410438924119564572734379240621266456895687180386128815696343451525966715363750643051790563459804000700418629569309859782918031355606650648548303286247773522618568250267088828555614084173613065094816272804499729746104738564160939425513399048156908258547622712341251918743796887671658878890157690319880220762392036355204308990089287447446402896345842883192916385235172615903958587581193538904131692243199115210506302358013641256274499246113005868788969276329884798881631391980781707495279056406059992903378339903741053263909927987580127345294698410180545679044406809185355136080900713875982710948479845602475424241003794610730541141816496804879740030019588476985953996485120509436121494955532361632219417366716277295140068807688503259474581397008834525114836658119477011789227681741707302803944769001543056584877816527491146429738914009536067610281076097636488383993702832820096003489982519047904971361194669727339638915733784323419300669144107654475899192119303384581714268893883504221603185981027708668456470734628285947433951921746178231192969128351382176925642448012480855688532743727699535680044319826234731088109368543017015127551844692057281720749406561187341957497832327800238372419149635854143199396619173589920480526010009058189067397356673515570018077991385478637266726094157705165370661931981087749279043738678520849807173004322279840872885229286473590335401553584923353150242952793491394191742261019209644104523725365747892410297905476434879550972369146770170486975535472001952913670012152220701380985986181100351432832704903222901656043307597523164715972361225386432187338625763174750207113168501353022090340143995113831166339851456392019330924789697822463679274444)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37682752606189445923608942236943417412207461508854100848229549882437306273753673702208533316386083522224891613153038436509744,42090488930283594953466891878406658026690826464174190498732525456809568637434944331443301724158469030052408436888,83730773274118651751083247155729414125104896883336684910641135173273353856955480686264947883598843864012898707609,1677026496120563267219174400007322886514850,2040889346100215287390643765510151683179862239200807331840115121666720650831121105407679956677376784817570383094477267262980074088776,312791155337426103939616288025832250123479552097001901508984607597360501799829195550242414523511363155278218932627830,312791155337426103939616288025832250086423368559689803888621446460058292199618417049794397532903412659616956175985015,312791155337426103939616288025832250123479552097028868037669987521979337434792945410318071598877366262078775937313144,312791155337426099837953795277062702819163912407851601023469876362629308233550969003209842813312398334529315386009977,38182514079275647420224245003255501556005438611279004542672085869183802011192585759974088866580460472544306243962,4660951425692828058296684560203947913024451805652978119732624862789257995305234418680078551957513733671070075,312791155337426103940083604450158033949657741123518654945920306946619881761020720650458852454555174974662432199387516,4660951425692828054222612728981432421623834985051848284154114538835978018143633153618097909289500461152446845,312791155337426099837953795277062399254911087961550410743739676928547048996769965095916195214101352327298419324463486,38182514079275647453623486871235735417416285701189515153839842811643270156246525320531824878119422668724672506239,38182514079275647453623486871235735421035119935448199733578677759659021941913500788911536897478722756073104714112,312791155337426099837920420480621631536507564939865832526590806197793468682234314818334945451655171412559925665180033,38182514079275647219942859355553810583195813399539706872961511300334669862400258866067110493212068012079534156162,568963797081644046603781847109514490388941914627669822175514747014982309450922259020035261735443481340291,312791155337426103666477015067663958082870429448862588766030124535997391010616859698481394455341249520158632375855492,312791155337426103666477015067663958082870429448929983696184329171865932083426861103113972368190004050621801355651461,312791155337426103939616288025832250123479552097001899863480050276154459644860012992891909540775497521698355584018822,568963797081644046603781847109513938208759694982570014537700378392540700379172270163247423797124667648391,4287251065323056764399899212627708668591764810212243556361493669952792693015647719301459727204514675993452378987457259912,35534320707622039817366996621888985472132892692297065140744717636897626920402618666910654671835092588301569854862822798895502,575683852328206624990348896334258935232754307698450032302187821644518153384461213079417273498221274048932,312791155337426103939616288025832250086423368891000588481235658896721240604002658398121265341504507879899222528600485,38182514110632894597074252966906703055676668151480499291581890022001930006750596808656306622884437317835517176231,4660951429247210675653005388943966843890650110396858366629642610878923937158373201314511680484363459790744012,4660951425692828050148541079854474659467538880947663923824963008176606526007370194059750516349221999680268768,312791155667696628251348510307314085616250719175013843056651370300116972208647944715767539332527693462202435510577648,522133102568937856083002395975676235761654015492512078980669186247359899140272863007572140900374412090623357251758578,1292694288860443200660725459582793507897767837124793562499942202939296002000146735530092365959181671948722350217253312033051725203503199132166655]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 37213911511206982251134389217498235652450143328624537402188631915113235538227984960711540955925696759548788038686216052733156447737056231983532330016461369212095532986865817189325559377465319096245751291180804815929197321058150997872878625542971574983660681432598090664198147698494756133696482199801049953015217622921971287318970019486522976069790330804299291944297887629220243561963114680602163840498811441578964711685409055332346231042814777946627674779686422395650902011314872818339305443681009227485512758381864140319238466816281804036141599943657737290180248885481934220916229661901795180909196443754018949340677901092018874753489449775148596749879801406758199375219505446783848856472351927737999326758670704111489237905874769504948162532082378160074966198969689175954155681565379068723484933011016815480588673131106517583476323628260537227309331560850049799050187534714874341401749239720442230965189171353733348780344609844941892777615160094650479008195353437262667123093410273097443560966786720820375571659355059609274088908726201365703488421984757694473398659018894911977440330095479856998807529691820838177857414156322389113074709603417754691175727056418070233843303150662191156477960439570114049147844833887745467704498766596493486905091235026120824602163942408932596827752386739275865544031431542422830715546888004200598398699306431732150044329145085027561897048492877860329725932933594017155823607954141004947313476726816163133229878779472222029348393572490117691093051354634573063840804643815211364817209942837882950757950131268072643878434360801467997984601762877946457621192520100218362952694714345880188099989452954380511014707618253487419545167210606052140887366983242423682736212767557375797638612498121751032982452627562827180160930753745716783182311815379936883633909043282963365273535530295888306348769988437471328563747033076798646852748274492480659896078439014855355661371600114482066668969551111683003256361440432909329472704248496249367722878410060214592032583170871380127124578817982538386113415609940109530944054680742227565836984538147658000793840449183110118015437718838582335158227474784130505244150979239545055999943073614810375127949386877117658529132971470961837790744182064655636759872875492710626259769869353798508570947585990795011176598290933856345099016747096076741346069645157682646982369367745964064561730480217077344863367923026413029535563068535971744554013442745806707826875137599549782850536795702513870283873342093695698203744150981564280607912367097129101826105976261851361993983273221854837221587093985883484591506520691503233297941787339461047281593720145478987052990913918333884031550790713923248000288412631929359118430608006324216493327946817439290236835643171932167386165055200154407637524034858741104841264306093542926047580021762340069620768025979769089775329347243143322352176107449375370732502087759841877842563876307074719544820480561365779796)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30506011840789780536657630504725004,344805285316883212046185059279164905832717639726771049512988477682397801571497385499931800907612759815799284305504787,69453588510942877086230228168755755491414909145101832890622696823642491159850116531757727418245294631,449620286416799187420929489592697095783955587048294929881313079226504359455272,20991059103942202519364934759708825076271956938720365114692702061858190959065471245665024161555430520627502944171486972324639,16589001847721957876065345566696891720943456578124156127713619490354349799089491780732093177801504,2562385146628543877441390840265888570100013415919619553682579332213740612758686331705487754353011248283028898459657808674,5013508843534999805240353307036538940716622540638118689915315737717468775367873788156084596088750192366660988175225301814,1113222590450879635523345686215724586961835764871010789400662551318221465499113416691938145715016043703121,5013659064134984093543078328685511795926580520975136113918628575586000719211534271953860499766104985747742160898236722010,249905249039367586058801637076544170901,9119519460973605974217692863641534416893371125853976988916496855741163416354920880090376264430898655443135388,41070664446238718404515533634872023142099135923899564977248343052911841919281356604411540081759049508174877240073886852295592,1125549915421391226243359989013893581877962308711459801,568963797081644050582367738387807075451840718024506340064399363816920505421925704749516531053073726024666,9119519460973605974207247861479215816391358585823119470408987789536144996066142665630969537540499482465119195,656364372812119843987452486515235005981506861341173517958437540409888276274274935235864157666260575926871538050116603,360840129982413602037568275335457343782646924756574617049390566748287072377959662345198593074139947868498209016418984697136262143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 46241669001547583971753659907456458993028929372261641878480197464032851156131144422502386728495961040110430069882222219814653303207559958937023569695537325121272249176865731589779023978571117226640099272395053715870811521002836176770041678781371958721063846815737969499425781424964363442375263989754095179326712296137450199294052424019688412971631003692126428450594089568877736392539483954275142277082940835480469174005333925453642851018049393730037275470078351423596817186297469675684466595128955895218891142625841720406958788273392336777265655213972969377243292389093959002016767015189171766323880055268097815717304601564900535223598608914406557015397147508433605565570233590924739083896500763985462161851390031219803913769805228806527476779695715046314373068675823512499804424823069802766749498686138171457965191650576138246655268531431599493052074379571895250381865813877267259442394093678572769883689965075172886782574864186531201513856445390659638715799030874958565753223632425960668041462757116648907188049105465369483679904899686588986456944057694833739988970356214104012535647604157835874932982094477988424955974118856991933511652507535647753448899312548292762105017885456366169336254062224837793078619850852140582579481214750450637922018522620465590802200393701394161108461151496907323493499858180064761519246436495915265585660934166977087998581689242099189369031959833413624185892768180605368685463520719936639914149815633387873621902772693182900582805216487081762075848473508141584616443819143480871236225539890364443793160945957613153543786669351057386094107535838736976886902909129460170507854269552861820473463010212858422572951091656638137768488382040559822616257125784042446165033755302692996374464593477707944450927334649462489077225767670435495294507043257862319962026290724408606782575991992585786451459076084322654292262779960654418682520487396438837493814838524512984909770929752790609345653885807550498333120631344173185120381899641145956111337506896454904336013643744739852620303834363616776346768418181770677026874472246826240834575417977603678781965358427872467140049669335550774393189900062997065055058772141787708864124126696717480328845080169086120668046925537603730411140629310265275680609019289486756299945643268520662285248186346458922239699776302989355815242909615819311291491238951619142845215854719262553039871228061013017223308059891599973217186421240280956499221704699152706428309184215241499643756694185943509035400736000001794511372247648828377331505446330191970453792578997871845516571958594563465229085721278435567414820705711881827551175014837277772065466238680325915924508566836789864263482320646119811941441772112259947489876413547595068192492794165113211028310360669649201281011587176768388538128033886275430328617369492788498425753995961895036943739227588306576)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20991059107636742175827972852247929383410130175332723900868487083000942964879067202653875046013067595781074962303895008816356,8000211494895783897655804066667156917099253024721626786630152713040955181934137483058494698926229626276031723,38182514079275647820750332742094824801233178340451520785729918788854976550483097715970101963888813188619023002860,112398250862265978701682653543884452662466427384458631883895365926272526316980348326577810790572704245537336425929812643051927600114245414130,1885587350758424384954979782527847653824674088246442630850450637470418536261866179042906760209908376164281430242369114419578831744244,4697654129345215359223327452766089640772899151496578337156877377387722872455233015530033053412002719993015544,30506011845625926032568558944955675,951960969014134770864399025561409989505005155585431344966763443060462980477406249739754690493652461006185,1731595971807591669278313096986976092363144826587814802691928256307572073083424966367141965167,10691958060745309499330998484715814132063937742781365366129,2582562669242502918968932579265023302541585327595164766736829825947523161842797721510580805424934740231902109091982585202,2562385146628745732207199422290194215085856515005666536120182844387661104328424922360877634702889649828074433850929950067,4277164151737036680928168778608515532495836805577489344226514845931166633847062590577242000513304779457755859743739587956,38483182627596004389643719328673350865933040891501430204540666128576966425365277966742161122509417566439573925237,38182514110634261729027946804242596945437468347663224495605792942277052350513480817232758159551349465731653807478,5137999136997509149593126814273481120646647864728675369598401348750378370857963286057624849842456974210903417,774433390934532282649847315567958651247591523090845671172939485237379084653772477450253728646765881511458088069165389957075975315647530140806525,38483182627596004222757494513259717345837436045215374280943444498406264420030355747523458375930894344592124128638,29858014607940891868926636300086655,19262634879964618208950751049444892891518173282677834804132931007993950158123789757053673659802253145677275302073904198144513288773414276,4660951425692828054222612607534975740487560433770735469593306201922293041705005034919523549331579911350103432,4660951425692828054222612728981432421071654811060529538060345394851678531583925900404059323880499054255385994,5986814250385851405855926941097637366848545248374916867019255341502088927420939638270721613356615275273262064277207776956447574483276795927829599916405970546175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 878520277640678935921894392876641976446342998528652917757933583995832451850060921298525418702798724208328541578968395476654121349359720640429836399660145993104496533075634280907204965104681571307884650617678855763528832329177209551946788345491479533502217865372861653575144029613419597051512660481171454079095505330320726259952945326910681646283173869710008590329004822516263229318109066220885573950780184817547584702643978617031619964669934639565088110389218251350413055575280007376343664476436204802268975580236528680150936383274110255567671588796054486457062743009926230970859597753391658189007572953226295272350486786713846088475551086299800156113908591642505473559021960414618682853412018268956758488491752560209281988491134670566853658948344159826774591190794185103301318605728956479503707361748129397468659123397484908816616019694274481492399971375096111292765608696901635162208074171332292354750962243254043501693242892173028945480367361952912221677454407568172536377114347248491432772175427463080914549927582695089134199129169066027099704461441659354532840048539703418115840157266061628955362300590707291358361607779177493434575982717685934407463419604246289395148267911699109734919776137152757404327872252324377820218365559993517597079979959317917605338261224237202650157323180933370608337901156978758097760995138015315823003811504231213071065373367944454600893091124848470324394473131791222301139868415835419891893843208166939908274469156425791358025757485899904659935181423530691347297751613511488372103633717021942338103338919598591834197755934658111902050568726679865073612646453994444414354091685982432102996141225942456537566483904898333304385267331138640856608969158500836693564644469695285824653099350732416883486047426689763732148483359875976409204329088317081080954915819371004480293661464823382411023153676661640145647698748760248554360342990361114558177208925323568167580593998992828203160721972135124117375428286699887189229613870655239206195363922672673008580410485960890052705140214049774825024118944189478952715237276624202633684650514206269552687522279444248613076329027344472025872479294290508716349191874115252478347570223653564098885681345218821132596479737903833273438708718842369661489664358338723690423743303495212307666954606117208124693620969965201661754806441829635073363758063422037387069023243017203169598081763263073021694028471047939411224124924435058638500030861570838000907781185490610911121046201556874837064951023530281335188170350992647762997120445015192444389947500079644487923719607731038800110632434499752568635123037931864598911633684782957782855184917961992517985916221455674137526491226739822797291759371865401583509188604237479754186525516547663141557381907264641089367361043836055865248850363460566960766708211088433232406958019052538409756307332136778201520649002864358767242600)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [189558958430644020493737226062113325607270396156640076205485087522011722651544734825591273674008175482160009927181654976488386091,137396854853381059034636891750491063454617769389683,69453588510942876721979810876431554694015801615692037895171414501366330925135289705713173942268702646,1305153123558599692064260925842848833395939838993936313,38182514099434170886295241804520479810306802536924453463956442341749200248445504447307707133121249265293025456058,1408686130622419114258769738396716948259657459694195124745105868252143183995547672958450246487751951895779082682887358541282223960046,75294328139944216122880830285031266003231720904234813080982515311359340564235724743020830220158286645185090080292906790314167226286113059649963077775359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7677291580286035313452384832278572272079559441982873915378059093255898102296351740677642191183516784711523007827172280471489863941021832079026220868959421436707476798839619645284363601265544583817049742207520047255318408712693058511837388875801139460079769044098129932786294573431750445215645345529893004077314609690804870534182628061115271658411253717799853299663144464404854436661367577117228453707512295176423939775170657827409813119682390041447618558131625783370503313277449041620351192954403079721737927449086599941343640189705217476461289395039521819043845959120007705646113155062013564886171312015946968571249792550654759356167864319884356438465355660449390020924224607464110619128643231700891812034615063836993364007339954686338896260524515515395267727045655649920443443947359966067895113361432131187034058480686749614747137187882388458878548417052409347257461006678333004835850007687591345824187677198919292439297446860067281720469097968287302915731957981424565259528650436846850719623193248930369341443711236198457385033436493737200575706311738439032900994911811569299819809050482952746956082214669354403582059479510102356059053751294639878125579374106116486485778823145415598780680323115943576636567456783329640652584708415512791255391860574033475105536481955775286935535417302642612053149817356062700006018262016957910690694560448795265955335365190943400953694403302867538074579648652195017760727185099150901696578407858494479903056287920684121553411965321544888439114242014283707076859549515546503902093333237910445497297144989602246995283341278078182734857819679887742506763531616332353310457152028448495056460946437070973482281813069469146605469973898220823554497754289773369365495465903730433067368969407515236672678350749878195132069163826642648806091678901942242337029508544499670075129254904214511334499020763499195927081277304632485311320895527968811155011132436403353638934623117989782308217143871683172322695573309846285391886252816963234964644840880281909837128766770185823791093091104431334565176407029061341212306444930033380026489620843217451731162346499346449632402094099153368922849072417503333091405736594068086723511273165527646418819142406683676805798696703028853057427910388827753121505189592085554137159829533329837258126246113139966914674721842310281680067289794256429728378415888367680045375517708515551132689418193142532634738650754231832745681540786520450265991971230129371935748855988128840897923303903193790739332747221024588584467177636437219570755564715294393194622829238121401874973571827390580824265835260448880202320990729358302818527855130369915483536625185988981443872063602502449077952098235443071756054564205973734614993277607839688442921361058967431638949964836819904338926329884886766790805428352420264572978463632)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4660951425692828078667044323548804252249044669331781250745229740624743645521323055488127665163991473092407514,568963797081644042623981758118139784404924973356435354633066614571131076381930329365548864273727608697051,568963797081644042623981758122663244268940451017700311178542273104257302818387600819921194054198744953056,568963797081644050582367738387807075451840718024506340064399363816920505421925704749516531053073726025959,568963797081644042624406746593754098530640678408356239178227694235394029175021236914377114867661006811372,568963797548927890291341203744268412118184700162520284431675996847441737303812526059632130998379500122349,128622135973327157169233536103088057260326878458151,568963797548903444365773371975035316681271383697757259924071635774957370063719760696091652459820321190184,568963797081644042624103204579343828363317740811768778217735202489747181739253085355695742973341650235692,36030112684213072837534056348495585903047554379287538387780690749231824685658805423194389216593163460254965199315434326831405,4398207114772415562795329009302034111111493584413943320666366869576675711536645037990788570880817888371610722438146535731,379282492154376138065138652479320125580940225843350101585732275767859018292762440742896519996374183845162855673475380,25453217183569095254258612970377957120074238608250667050820240363427767986045441437407033034399477720321545016671476681650487,36030112684215628106932719348798829255821375949075644267241325617984597870445582979220814554710574251416582574013557845897529,36030112684213072837534056348528960697997202417276027391162678760288387743318347368738073154513065759004490222846876231774522,36030112684215477800207426197973677598301896264211869669282236268683254936860674904249714463164410744658029085745012082323771,3107082175728649323029615841110590468759062330108724005227080122488741209234062675464060205684006391152621527963061563708,36030112684213072837489259813113857760223241690444054828393045966260375192640161781516441914410161040114938809527268456640829,641552095899126890321871013145901054971002240362385730969263103739869604146512073350939465108126815941408819754676542,30994037522091017821628407082889535,24502874150370311997626827445580096,3833406445277409313908570159594450071083737976456722001959595714640791672949853632043598534530553642633876060599241257281,36031827495234866817761970658309115530265565729932372035848727504034614189979305126420189774411866920858189514303221610426691,2085256124882482761292313266875339408971252721567205752987101119334904890391254107856870507344259408231443740776418183679001913045316,19808706632914658397964517043919363965115541910655323527582591594306253959795974955530109662010556408841793087674233126537012671743635781,94535326041813022784405189888666827544872012096050496969231495823181264978605109667933401991962258737303870526140116171158145737228233584967,11539956784089952191125123215664762786624763729379143652511517123774435609455395317280897403877046938475256372209984969970483376127324488,38182514079275647453566441409403350840627852607377426241084080989575230442519704924204422176420806088851112177995,69453588510942877268355436814917855890114462909806730388348337984780571277207529944780004156233593169,4660951425692827997175658562533446603340093277736752838975449242204465366958479628622140716361500126039093586,4660951425692828119412738296800336925056073066357953389586165835108243273844759158536824048846118457249476947,4660951425692828037929309950475254327749624000990239664167028263867603857529379328453999420324600076411449684,4660951428973804335053636928688174704911873188961835859803406745177362952307336222594296500733843961498677589,568963797281921362657322105500545625064237048324538013263519736859058991764237642811853008898684505665878,568963797281913214513416767556200551281483410811893807389945073114056447202440225286653955551859772076375,568963797215155470003495570235599771878128695662746690745542177573156216073828532206222875006400777531737,38182514110635902167071526602730246146487633898314223191829090486483227585786782809585587320091970810835271528794,38182514097194426144117443561841874447178064123389785728571874012323020715654321861695268905654335922421924737371,4660951425692828058296684560203943389564520391954153535497798761747976502559464373530303693830110366857802076,4660951425692828058296684560203947008398754650638733274332746777499762169534932753242323053130197715290009949,7780116269235404211426528944319675540549260381681941739593419780617108395145053671316081148641676878801908062,568963797081644052571903665855976132792264036246905638251206574635696648177061688956771111954036090319199,568963797081644044614488901470367369587233994207968404386419694618557207930298189201214963944313036321120,4599945386497735098096794639888165284064611976150502366605743877025648725327931781040249253423847992589841195475165884769,4660951425692827997177150775150398952054439660089651005870483424712523112696584565389663444508939070830915938,69453588510942876296872773208332915560172390465252270179427720798498810236070657470804829012177826147,568963797081644050582367738387807075451840718024506340064399363816920505421925704749516531053073726026084,690804603644631188882184399853241552627651781576728257647614525928725044756824977969672704590670325526370403238392165,38182514099434170886246355925027870602956212772684598737114999260743037778238640265772184189824476200501436854630,38182514079275647720625941429162835221620836802712966984054586112331289288320558683265680148325722842601745396071,522114764616317324754614755345953965644799659616825174578238689634270694419073807396978865976211257220159049688002920,20991059122413396394878381929124127282273070862325612421326009777418313409252044931090859586263696496719929069455152469094761,4277164151736871524389804976962479502967645270178154731701276336277089503280234750711571266323532275882700724998143848811,63734712477577798431959809002009446877671635646256457149968241466893228319425101325079997749221204722847179714924,562748083506349131442277515449227067403523841921877691681657471727928725108038891852841067804073530639745211451945325,38182514110632894597155742860455101465500322660946784588350476288833269400930733174284001773852144038386226803055,561516770812711803966893889155720976757185627481991553842235697048986745935035749247244811274090575681992322734731632,4660951425692827997176653451913984641952352860851670486153144783210505907118673046297523695617363443944894834,685879352870070679436352482174202118427745883810758400973390560636026938124927674896626147990235607664894495728710003,568963797081644055556814418760808850260017256081242438307264682839309022580471456520597546171838947766645,38182514079275647620501548124509504576699893387056010041726369817918779367947946982637002671953761623966327353718,46030783163024937162491076002395947954710126888884190403163718602592409401297078075679332213770540446907598815307310439706999,69453588510942876296872773207780735377952745365444632365059098356889738486081800682966890693364134264,951960969014077732363209842014796598937078935378215926009362191454193254952531327462295796148584910532985,573444107586085859280191280145342906502447066552775573568665284997582154247959049970386394130750858441083,38182514097194426144088925058173191641970305883752054434317153454811697608145415895404307567457649208535357174142,94535326008536247509878236705240365233510573253010485577906768277982323576970146328406100387697215087055448436267377732527548993327381721471,38182514090475191917535135601535446612175940572527216234102484036076490700497122749318650363781387879271425487232,6344158336302521873210757987299757267487732637763538759315561494417899607088416316154198593506807304736112797850658683844836817567665678984287465857,4660951429520617016244415948916367810621323116311454064948527386183205847297800373161026965747649696743141762,6344158332953112716120374329658543422351483204877965904925103901383405836017224215136403806213565046844904345371346388867558832794733631819107905923,38182514090475191917555504965923817818880692317066825048028389783489340626306513106959655359598640333084692689286,30506011840789042396678704749785483,516252576647853540231834552020304609921905524644046262883522668176302588784147862441465534217450391729492193890624299030731460297088308387079800532009857420,312791155337426099838154044061679984575135620694310175326895161599647848928418530773206572684492903087328932877414871,568963797081644042624103204579343828363332550352784669072114597212390197893797929978486445192111787717081,192501458196995317666762106714236711094070209294699703305311392593441569044547895205276134577348567528533838124762554619083493790865553827163289957201969258219113370124792306446818,1146361581145139752350386892344888600720928610583311825917565955534831618732101899573202505519678286922383468424501642070152998283609881123598847]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 14185186585141461094125898894515295384114256370345994043470531852986326815669738010245549257144282268864423062222257472715419398942689383126126958087609074298502762594300447421667387879922984991059652557259058943835769264635357680478670352246162400300075058045503386098674222807322453894562526284413299069583656480894852389082483364155318800981278246901617176139747758225044947274039822378454694830469853789004559205390420522773395807950066995052714378033108227853468335329495614475609066359422028413859238167764968564122355245617036103471649812175312252018652465722786442358609653114790927807692112312270173633706511367233379670704723594362445975312022957212186683385781397084113552586377469423284375292701869565831685070246545046502448463662759161135453154631460525600280931040985045872814400977790843474246298582321581545353498570558017428648513699202345174896392960426833584405255642068609211270060659005160153610560308812016192903177399817074014505562601272490789868505096443427805143468392599967652290836479835031579752519088076205636754675516950884954706614036266576035729089252111748336578177654593448332249077864179782394150775378299763589585029454126016795797740344811410510487239078328649572402191470592701093899536987209254822749191460289782512929395554261423112194998262797732998645500173476255292589142558021870111641780077673126033138055239892611674708134769389935300248391567500585798684119421623593335121847234388698873819620023382663628047092290533247918755407249722934554253608912571317142376670510177375264483727068391541681780306683180113651499076913773165440285939105413038421356942986061144251416027846957507508108614505392315078746048785596323433698131717160805393692082750558654297078083743029944037176456279083573319993475073283685896656956490832808328587914886110199189723225548815777056316052102515353549066000283564868127783278036708445727426623134467686780488980806096584065308706773441594728877425788604397323311029603766743931612279050053503308568260893614152004856807657721353618333128456093923227993110388335366050788256633261325591899709531560667053685390946314875810201600178979319119998442154072306736987307114863147556329169324347750906638914682813838274893097443340073875503950612486539327794295317022934979212587388389962657604849889570161418953253296045065988796522921107637912526568021731749799434801237528363564818746270397249197356808622893824935217684886928171348815822213229608874905136487439500372885309547178927765603406694954561662450763610303099368001381928346137949746449192807629446753904034042323724621769915328106410518822668191991856521369868106464051635445413061670070985247932356214641004886524642589206457747892533535932150053652558796688501214884842293392142150888379668767123220458114980553610634096128885619855643069405603407392521264772903226595386746973963865179137687756170404793741414942661178581999734127185167443898254933411107419326291108493309489427364146311399976306901842423123963051584637935319754380582541722209241912524014004304345680243264139119542113123344074747627611220696914874056719328673077985672231090898074755265132242926882599353568688520098573656695050486770500897126113662724936804560015112)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4660951425692827997175658562503801113292992194019339746839403904077000231709347731726300963435767079616230104,6344158336302521873210758400469830831843557346566016888693431749090855358880867037345527609736004724160725562681469739230297588068721196392310223654,568963797081644042624528163399518206597596182644902313832942623708432853414071763943116830504500427076441,18418250380649432011517205115319132,951960969014077732363209842014796598937077289070091496969610396635721832693456057998070181068579849483102,312791155722751794579640887833554472645208690240533440058063564560616280266888920536925842163131090382206860787823459,308697109349908867008567694727055318185548442172854315034179627462758676301016931381786170076497021001810760122677565763096785768,3001022965950300001801122263914,376819866767137319851499750822492591253560326825472938771751923102494249600500410339994992262924133317595974758151019,5198745746864216646337452038105947616125751321200570086254,434691563368055874458040226737852992963915337105038167464380002060996053767518421461781762036092500151071066309112690,23139521292803225157926907478285318067293749530839853052427378847299048200651922999392601588597380930904593107979346955580336,2351395859370781809002685709354623981961477913156610434733126226332818164231875287780894741563939295032768218719070727579914765185981,568963797281905064875659611675657603410077369372419194634240009159330566789274538696163766207735562089426,83086567542028947580401563312352703472,6344158334069718756235002613879986369365183599050021465808818307104581551421646305111972864257722729664519358524473540980358347507494672684170720255]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1084306313870135470224922416076004054511289128934465007514101789284317795458826001694004595415578276480789689096354806182728706432892972794374879451369290450792419613005366791939264790279712967639926693017966369234560752621893889960104919594038574869787071073306589358311136389659956516933631453560485009274345815683857493445516812244607744760567777085674675438277814416070636595874300770201580728545938015993719514752437577385597212957691134547268533632922478349892545749563400216846660988092421658963348779249144352202569460228894630291208969923026774387622633421245756434576925119123620344650549352107892534387031617844439418954191612175615756671072967973630597096786548244132464468333199183226709663394302161398009554974148399087936015141641703018859154777059278648230771691287748150026144891596480320200165100895489296257267597644089207931364961145562293948231154407109055755280774978347258244604337242254119457531589955666805718753951777525251757312485557498109272976798308896612682962732121354180896897777095400506259464748673773554808230177990113958022806309021533199041400410867995871925618246302872709976075860499508075335937572219749558282061702005266390016311523359419617777704114262647018337932207227724620567210663787846919407016736620611914212289667472143943523311390159731234938497853769072414386278044766811743348445353373839336916496638377850094385804958746405993666178875172439370004777394589133787771927379050098827096624005644938719555919901320849862229152610509123602562645828948938562899504070891734267363322913223866481228522211583298933262229182442803968966898174448023918074858842196194073256266893075298849488016251314351768011635523634704880673624014537802789944195008184675028678986934453612676586479875501499022844140573936695976329559684654952869699138609777135945343497172028752289098623846857879421348756597159040054469861039542938291367549010642373508918583723159349407153783711427311226637978512119749021469523156427003437596542517568983236426262922100616114101336007726965358463034196589236927367724162282242939119386850245263840256364730995369350301387475859791793943602686461513238653105881870128639011099214520496639558131179124624012041476362171238289040965093862205051901295844376650029412650218597706877701785251891257683921327167076237358727259461512206744679008378411444429004147518833952637227129615350177954206206814205259361766438304159405803619616399312000469965800824625106342520951316766800807550847445582048408804031181788070902217674003675236830332324663769159311801747642689222479422553869867232387470749775075282220880493530725582142849296380660954567281057415931692470254020086094720499133779792186749553032253766799444467837352356294306705107764289969886173262035943523511289943778850004287512672309909924515489599927102764247021452127186642782321794114673548627533664123638386892975339116480356)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8478221253777206579208102198215421799066497236992752974250378217393766905039282201826298970617117]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 286 s18 13312 (Replay.Compact.unpack 286 13312 5119710731542239155001882968399480245700858208887610312558962015260754840155739020421808137833264258435819974683533232188310343421635738764293940795342033265335710100068213794330786385686645128149886693156265227831197796211532070027914865382170540998985990765111176567780564594039088140159990386478449506427530526488049528523535940699528130901914666258254369447308341818305945346978126758412986807135639309945889030861074920756960312133916249858031858743790456499971108721504873740701704484874026364236976244547848029840714696976520220093706343361758295337229678525658459289650362906335414492799718214316714491943721529208625711117873063148935422748553351884322789328211151530438166526337548457911544931344768494715462239470489029902581222839829158499062342819687328979409966421333845672531692456568040972114432712797644047596710110536671782159330571989281932023236186563009816601347374423128237822546507562806667622636861337971175946448435899392201682038192272617584797418596901968011568980600058455634260753472500081595393701131226274967938103612803190497400467637429908061074526693154063193199093806190421329615615552945835355089734898704947467759938101530408475404183346340213930502317746144135777224467570690908755511963517910108702182973105777422478138157694142354927923943204764607031807404268398767983395749008305715991459085783002580349592644627422323279456982771320826193698737610891118699342220040242754800860543331673085782582086713283550104204081766473165212635539576078080972699426927125803289333104)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699979789313877431603642602545096530031634416944389666315239432 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13597
  rw [show get s19 13597 = 32566525340634699979789313877431603642602545096530031634416944389666315239432 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699979789313877431603642602545096530031634416944389666315239432)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699979789313877431603642602545096530031634416944389666315239432 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699979789313877431603642602545096530031634416944389666315239432 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=193 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b36,b38,b39,b48,b49,b60,b61,b63,b65,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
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
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b36 b38 b39 b48 b49 b60 b61 b63 b65 b76 b77 b84 b86 b96 b112 b113 b125 b127
