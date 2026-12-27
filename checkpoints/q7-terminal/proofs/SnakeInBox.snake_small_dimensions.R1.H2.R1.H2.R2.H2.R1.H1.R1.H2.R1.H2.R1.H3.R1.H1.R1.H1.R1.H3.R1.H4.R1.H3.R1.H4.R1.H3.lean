import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 12645390409731)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 22541666164741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134926082057)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 663578176264681548157429039108) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4342029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374797) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530539777937239348428750854) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 15944596496389))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 17044108140551)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 48934106112023) (leaf 4210967))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4374807) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110829595))) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 15944730714125) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 35736342749209))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732825) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358437) (leaf 25841275035655)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284696619459513999394) (leaf 727958915513773156287776047110)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))) (.fork (leaf 4374823) (.fork (leaf 57727112241189) (leaf 92911484330021))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92911484329993) (leaf 92915779313703)) (.fork (leaf 92915779313701) (.fork (leaf 732891937394506634678946267144) (leaf 32438747504683)))) (.fork (.fork (leaf 58827026571307) (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882))) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 742816011366238556284191539212))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 52, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366184511439194325004) (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4374829))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4374831))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 64324987297813) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 67624059232283))) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 68723839311931))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106107234672701) (leaf 106107234672697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305)))) (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4374849))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 48933972287557)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523123271) (leaf 57729259987013)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 57729259970569)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342095) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 63228026216531) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 48934106603603) (.fork (leaf 4243795) (leaf 4342099))) (.fork (leaf 51132995624981) (.fork (leaf 46734814781461) (leaf 64327135158293))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276565) (leaf 47834326425623)) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342103) (leaf 4391255)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426767385) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 52232909938767))) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364353055))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4325727) (leaf 4391263)))) (.fork (.fork (leaf 4366867) (.fork (leaf 124801482776643) (leaf 124802288083011))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 886434585716887172541300916262) (leaf 4211047))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (leaf 68726792478765) (.fork (leaf 68726792429613) (leaf 69826438324303))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076637231) (leaf 69826438291535)) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 66528440393843))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 69826975260759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975162455) (leaf 926053502972486242928262037558)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 4260215) (leaf 4325751)))) (.fork (.fork (leaf 66528440393833) (leaf 70926621139049)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4391293))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69826975096895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4358527) (leaf 70927023841345))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 89619258433539) (leaf 107211444477955)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 78624276406403) (leaf 83022322917507))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 970605442699177659059233914888) (leaf 4424073)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 980500500680297353643172069388))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 86, 6] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912723607693) (leaf 4489613)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538767) (leaf 79724190736521)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 1000319630567095617528907464724))) (.fork (leaf 4424085) (.fork (leaf 4522389) (leaf 100615985504407))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926))) (.fork (leaf 119311441272983) (.fork (leaf 135804115935383) (leaf 4456855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473239) (leaf 4522391)) (.fork (leaf 4538775) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307280507017) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 66, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 92919940849705) (leaf 128104447385737))) (.fork (leaf 128105521160329) (.fork (leaf 101716168089641) (leaf 128104447156265))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 1049843277800734667185996464264) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571561) (leaf 131403384938639)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213631667))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 134702859460787))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4440501) (leaf 105015642841239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 82, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135801968320663)))) (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456887) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184537) (leaf 103916399648923)) (.fork (leaf 106115557187765) (.fork (leaf 139101174472891) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472861) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 106115691421761) (.fork (leaf 106115691388993) (leaf 106115691192385))) (.fork (leaf 141300197744705) (.fork (leaf 106115557171265) (leaf 106115556974657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197728321) (leaf 106115288539201)) (.fork (leaf 141300197695553) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 112713432342661)))) (.fork (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 118211393167559) (leaf 118210990497927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055))) (.fork (leaf 4587975) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4587977) (.fork (leaf 130306960629957) (leaf 121509793800333))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170440675999679115264076) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (.fork (leaf 132507057660109) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 122609439662223) (leaf 131405532684431))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491791) (leaf 132507191877839)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 123709890961621) (.fork (leaf 135804116066455) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 123709622509769))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 123709622394969) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 4424153) (leaf 4456921))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4587993) (.fork (leaf 122610379350171) (leaf 138003542139035)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 139103322218701))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863261) (leaf 123709890863197)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699579551)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4587999))) (.fork (leaf 123710025212121) (.fork (leaf 123709890961617) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588001) (leaf 133605898084451)) (.fork (leaf 133605897822307) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705812644067) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835670185) (leaf 131407546245347)) (.fork (leaf 138004616012003) (.fork (leaf 130307900334251) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 139104396091627) (leaf 132507057873101))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057627245) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4588015)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 140204444672243))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995245751))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 136905775554777) (leaf 136905641238745)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (leaf 140204713140347) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067245805)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959))) (.fork (leaf 141304359002305) (.fork (leaf 141304358969537) (leaf 141304358904001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1253401) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1335331))) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1433647))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 11 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 16 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1482805) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 25 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 41 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 94019585925161) (leaf 110512260587561))) (.fork (leaf 111611772231721) (.fork (leaf 138000051691561) (leaf 111611906449451))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 20 (by decide)),(uniqueC h sub rfl (by decide) 19 35 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 19 36 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 20 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138002199175241) (leaf 138002333392971)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10201686040)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),(uniqueC h sub rfl (by decide) 36 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 16 0 (by decide)),⟨(jointC h 4 0 21 0 (by decide)),(jointC h 4 1 21 0 (by decide))⟩⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214951990) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) :=
  ⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 0 32 1 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664225296))))) :=
  ⟨⟨⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩,⟨(jointC h 7 0 8 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 21 0 (by decide))⟩⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) :=
  ⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨(jointC h 8 0 21 0 (by decide)),⟨(jointC h 8 1 21 0 (by decide)),(jointC h 8 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12215017526) (leaf 548883)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 16912449555))) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806))))) :=
  ⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 0 32 0 (by decide))⟩,⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 8 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 136349643374616) (leaf 138548666662936))))) :=
  ⟨⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 21 0 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139648178307096) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) :=
  ⟨⟨⟨(jointC h 11 0 62 0 (by decide)),(jointC h 16 0 21 0 (by decide))⟩,⟨(jointC h 16 1 21 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 95669054717996))) (.fork (leaf 100067101294636) (.fork (leaf 11543273516) (leaf 13087637548))))) :=
  ⟨⟨⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 62 0 (by decide)),⟨(jointC h 16 1 62 0 (by decide)),(jointC h 21 0 22 0 (by decide))⟩⟩,⟨(jointC h 21 0 26 0 (by decide)),⟨(jointC h 21 0 32 0 (by decide)),(jointC h 21 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109962706092076) (leaf 117659287601196)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 136351119769646))))) :=
  ⟨⟨⟨(jointC h 21 0 35 0 (by decide)),(jointC h 21 0 42 0 (by decide))⟩,⟨(jointC h 21 0 59 0 (by decide)),⟨(jointC h 21 0 61 0 (by decide)),(jointC h 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (leaf 139650191573046) (.fork (leaf 13422362691) (leaf 13423370312))))) :=
  ⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨(jointC h 26 0 62 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))) (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456))))) :=
  ⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139651399532616) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 138555109113976) (leaf 139654620758136)))) (.fork (.fork (leaf 139654889193596) (.fork (leaf 2301963) (leaf 2465803))) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2695179))))) :=
  ⟨⟨⟨(jointC h 35 0 62 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 61 0 62 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))) (.fork (leaf 3596299) (.fork (leaf 3596427) (leaf 3678347))))) :=
  ⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨(endpointC h 4 0 26 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743883) (leaf 3776651)) (.fork (leaf 3858571) (.fork (leaf 3940491) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 4186251) (leaf 18858770448))))) :=
  ⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 42 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 4 1 62 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20200947728) (leaf 20335165456)) (.fork (leaf 21543125008) (.fork (leaf 22885302288) (leaf 23019520016)))) (.fork (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576))) (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 28522446864))))) :=
  ⟨⟨⟨(endpointC h 7 0 21 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩,⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 31609454608) (leaf 32280543248)))) (.fork (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440))) (.fork (leaf 2301971) (.fork (leaf 2465811) (leaf 2482195))))) :=
  ⟨⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩,⟨(endpointC h 8 0 11 0 (by decide)),⟨(endpointC h 8 0 21 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629651) (leaf 2793491)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121171)))) (.fork (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285011))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747))))) :=
  ⟨⟨⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 41 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571)))) (.fork (.fork (leaf 22482714648) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28522512408))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34159656984) (.fork (leaf 2301987) (leaf 2433059))) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2629667))))) :=
  ⟨⟨⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3137571)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))) (.fork (leaf 3481763) (.fork (leaf 3596323) (leaf 3596451))))) :=
  ⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 0 26 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776675) (.fork (leaf 3858595) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 4169891) (.fork (leaf 4186275) (leaf 18858999852))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 42 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 16 1 62 1 (by decide)),(endpointC h 21 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335394860) (leaf 22080225324)) (.fork (leaf 22482878508) (.fork (leaf 22885531692) (leaf 23019749420)))) (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 27448934444))))) :=
  ⟨⟨⟨(endpointC h 21 0 22 0 (by decide)),(endpointC h 21 0 35 0 (by decide))⟩,⟨(endpointC h 21 0 38 0 (by decide)),⟨(endpointC h 21 0 41 0 (by decide)),(endpointC h 21 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 59 0 (by decide)),(endpointC h 21 0 61 0 (by decide))⟩,⟨(endpointC h 21 0 62 0 (by decide)),⟨(endpointC h 21 0 7 1 (by decide)),(endpointC h 21 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27851587628) (leaf 28522676268)) (.fork (leaf 29327982636) (.fork (leaf 29462200364) (leaf 30133289004)))) (.fork (.fork (leaf 30670159916) (.fork (leaf 32280772652) (leaf 33354514476))) (.fork (leaf 33891385388) (.fork (leaf 34159820844) (leaf 34294038572))))) :=
  ⟨⟨⟨(endpointC h 21 0 14 1 (by decide)),(endpointC h 21 0 19 1 (by decide))⟩,⟨(endpointC h 21 0 25 1 (by decide)),⟨(endpointC h 21 0 26 1 (by decide)),(endpointC h 21 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 35 1 (by decide)),⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩⟩,⟨(endpointC h 21 0 59 1 (by decide)),⟨(endpointC h 21 0 61 1 (by decide)),(endpointC h 21 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859016238) (leaf 20201193518)) (.fork (leaf 21543370798) (.fork (leaf 22482894894) (leaf 23019765806)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 25704120366))) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654))))) :=
  ⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 62 0 (by decide))⟩⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29327999022) (leaf 29462216750)) (.fork (leaf 30133305390) (.fork (leaf 31609700398) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (leaf 18859081782) (.fork (leaf 20201259062) (leaf 22080307254))))) :=
  ⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 42 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 32280854582))) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 34294120502))))) :=
  ⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2465859) (.fork (leaf 2465987) (leaf 2482243)))) (.fork (.fork (leaf 2482371) (.fork (leaf 2629699) (leaf 2695235))) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539))))) :=
  ⟨⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),⟨(endpointC h 32 1 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2809923) (leaf 2810051)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (.fork (leaf 3137603) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))) :=
  ⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 1 42 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 0 (by decide)),⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481795) (leaf 3596355)) (.fork (leaf 3596483) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3858627))) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 26 1 (by decide))⟩,⟨(endpointC h 32 1 26 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 42 1 (by decide))⟩⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 4137155) (.fork (leaf 4169795) (leaf 4169923)))) (.fork (.fork (leaf 4186307) (.fork (leaf 20201406536) (leaf 23019978824))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384))))) :=
  ⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 62 1 (by decide)),⟨(endpointC h 35 0 21 0 (by decide)),(endpointC h 35 0 42 0 (by decide))⟩⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29462429768)))) (.fork (.fork (leaf 30133518408) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (leaf 33891614792) (.fork (leaf 34294267976) (leaf 18859343958))))) :=
  ⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201521238) (leaf 21543698518)) (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 25704448086)))) (.fork (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 28523020374))) (.fork (leaf 29462544470) (.fork (leaf 30133633110) (leaf 30670504022))))) :=
  ⟨⟨⟨(endpointC h 42 0 21 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 59 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩,⟨(endpointC h 42 0 26 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 34160164950) (.fork (leaf 20201799800) (leaf 25570508920)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 29328605304))) (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 30670782584))))) :=
  ⟨⟨⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 59 0 21 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩,⟨(endpointC h 59 0 26 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31610306680) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240)))) (.fork (.fork (leaf 17651695740) (.fork (leaf 18859655292) (leaf 20201832572))) (.fork (leaf 20336050300) (.fork (leaf 22080880764) (leaf 22483533948))))) :=
  ⟨⟨⟨(endpointC h 59 0 42 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 2 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22886187132) (leaf 23020404860)) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 25704759420)))) (.fork (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28523331708))) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444))))) :=
  ⟨⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 61 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670815356) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 18859671678)))) (.fork (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 22080897150))) (.fork (leaf 22483550334) (.fork (leaf 25302122622) (leaf 25570558078))))) :=
  ⟨⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 21 0 (by decide)),⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 35 0 (by decide))⟩⟩,⟨(endpointC h 62 0 38 0 (by decide)),⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 28523348094) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩,⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 35 1 (by decide)),⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 12645390409731)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134926082057)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 663578176264681548157429039108) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4342029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374797) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530539777937239348428750854) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 17044108140551)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 48934106112023) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4374807) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110829595))) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 15944730714125) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))))) (.fork (.fork (.fork (.fork (leaf 4358437) (leaf 25841275035655)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284696619459513999394) (leaf 727958915513773156287776047110)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))) (.fork (leaf 4374823) (.fork (leaf 57727112241189) (leaf 92911484330021))))) (.fork (.fork (.fork (leaf 92911484329993) (leaf 92915779313703)) (.fork (leaf 92915779313701) (.fork (leaf 732891937394506634678946267144) (leaf 32438747504683)))) (.fork (.fork (leaf 58827026571307) (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882))) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 742816011366238556284191539212))))))) (.fork (.fork (.fork (.fork (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366184511439194325004) (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4374829))))) (.fork (.fork (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4374831)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 64324987297813) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 67624059232283))) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106107234672701) (leaf 106107234672697))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305)))) (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377))))) (.fork (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4374849))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 48933972287557)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 57729259987013)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 57729259970569)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 58829979639883) (leaf 817101480593356629586108497930))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 63228026216531) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 48934106603603) (.fork (leaf 4243795) (leaf 4342099))) (.fork (leaf 51132995624981) (.fork (leaf 46734814781461) (leaf 64327135158293))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 47834326425623)) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4342103) (leaf 4391255)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 52232909938767))) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4325727) (leaf 4391263)))) (.fork (.fork (leaf 4366867) (.fork (leaf 124801482776643) (leaf 124802288083011))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 886434585716887172541300916262) (leaf 4211047))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (leaf 68726792478765) (.fork (leaf 68726792429613) (leaf 69826438324303)))))) (.fork (.fork (.fork (.fork (leaf 61030076637231) (leaf 69826438291535)) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 66528440393843))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 69826975260759)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 926053502972486242928262037558)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 4260215) (leaf 4325751)))) (.fork (.fork (leaf 66528440393833) (leaf 70926621139049)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901619)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4391293))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69826975096895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4358527) (leaf 70927023841345))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 89619258433539) (leaf 107211444477955)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 970605442699177659059233914888) (leaf 4424073)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 980500500680297353643172069388)))))) (.fork (.fork (.fork (.fork (leaf 114912723607693) (leaf 4489613)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999))))) (.fork (.fork (.fork (leaf 4538767) (leaf 79724190736521)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 1000319630567095617528907464724))) (.fork (leaf 4424085) (.fork (leaf 4522389) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926))) (.fork (leaf 119311441272983) (.fork (leaf 135804115935383) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4522391)) (.fork (leaf 4538775) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307280507017) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 92919940849705) (leaf 128104447385737))) (.fork (leaf 128105521160329) (.fork (leaf 101716168089641) (leaf 128104447156265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 1049843277800734667185996464264) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 131403384938639)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213631667))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 134702859460787)))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4440501) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135801968320663)))) (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 103916399648923)) (.fork (leaf 106115557187765) (.fork (leaf 139101174472891) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472861) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 106115691421761) (.fork (leaf 106115691388993) (leaf 106115691192385))) (.fork (leaf 141300197744705) (.fork (leaf 106115557171265) (leaf 106115556974657))))) (.fork (.fork (.fork (leaf 141300197728321) (leaf 106115288539201)) (.fork (leaf 141300197695553) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 112713432342661)))) (.fork (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 118211393167559) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055))) (.fork (leaf 4587975) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4587977) (.fork (leaf 130306960629957) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170440675999679115264076) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (.fork (leaf 132507057660109) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 122609439662223) (leaf 131405532684431))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 132507191877839)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 123709890961621) (.fork (leaf 135804116066455) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 123709622394969) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 4424153) (leaf 4456921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4587993) (.fork (leaf 122610379350171) (leaf 138003542139035)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 123709890863197)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699579551)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4587999))) (.fork (leaf 123710025212121) (.fork (leaf 123709890961617) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588001) (leaf 133605898084451)) (.fork (leaf 133605897822307) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 131407546245347)) (.fork (leaf 138004616012003) (.fork (leaf 130307900334251) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 139104396091627) (leaf 132507057873101))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057627245) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4588015)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 140204444672243))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 136905775554777) (leaf 136905641238745)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (leaf 140204713140347) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067245805)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959))) (.fork (leaf 141304359002305) (.fork (leaf 141304358969537) (leaf 141304358904001)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1253401) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1335331))) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1433647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 94019585925161) (leaf 110512260587561))) (.fork (leaf 111611772231721) (.fork (leaf 138000051691561) (leaf 111611906449451))))) (.fork (.fork (.fork (leaf 138002199175241) (leaf 138002333392971)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10201686040)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664225296)))))) (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 548883)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 16912449555))) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 95669054717996))) (.fork (leaf 100067101294636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 117659287601196)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (leaf 139650191573046) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))) (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456)))))) (.fork (.fork (.fork (.fork (leaf 139651399532616) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 138555109113976) (leaf 139654620758136)))) (.fork (.fork (leaf 139654889193596) (.fork (leaf 2301963) (leaf 2465803))) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2695179))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3088523)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))) (.fork (leaf 3596299) (.fork (leaf 3596427) (leaf 3678347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3776651)) (.fork (leaf 3858571) (.fork (leaf 3940491) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 4186251) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 20200947728) (leaf 20335165456)) (.fork (leaf 21543125008) (.fork (leaf 22885302288) (leaf 23019520016)))) (.fork (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576))) (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 28522446864)))))) (.fork (.fork (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 31609454608) (leaf 32280543248)))) (.fork (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440))) (.fork (leaf 2301971) (.fork (leaf 2465811) (leaf 2482195))))) (.fork (.fork (.fork (leaf 2629651) (leaf 2793491)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121171)))) (.fork (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3285011))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571)))) (.fork (.fork (leaf 22482714648) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28522512408))))) (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34159656984) (.fork (leaf 2301987) (leaf 2433059))) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3137571)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))) (.fork (leaf 3481763) (.fork (leaf 3596323) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776675) (.fork (leaf 3858595) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 4169891) (.fork (leaf 4186275) (leaf 18858999852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335394860) (leaf 22080225324)) (.fork (leaf 22482878508) (.fork (leaf 22885531692) (leaf 23019749420)))) (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 27448934444))))) (.fork (.fork (.fork (leaf 27851587628) (leaf 28522676268)) (.fork (leaf 29327982636) (.fork (leaf 29462200364) (leaf 30133289004)))) (.fork (.fork (leaf 30670159916) (.fork (leaf 32280772652) (leaf 33354514476))) (.fork (leaf 33891385388) (.fork (leaf 34159820844) (leaf 34294038572)))))) (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 20201193518)) (.fork (leaf 21543370798) (.fork (leaf 22482894894) (leaf 23019765806)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 25704120366))) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 29462216750)) (.fork (leaf 30133305390) (.fork (leaf 31609700398) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (leaf 18859081782) (.fork (leaf 20201259062) (leaf 22080307254))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 32280854582))) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 34294120502))))) (.fork (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2465859) (.fork (leaf 2465987) (leaf 2482243)))) (.fork (.fork (leaf 2482371) (.fork (leaf 2629699) (leaf 2695235))) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539)))))) (.fork (.fork (.fork (.fork (leaf 2809923) (leaf 2810051)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (.fork (leaf 3137603) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3596355)) (.fork (leaf 3596483) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3858627))) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 4137155) (.fork (leaf 4169795) (leaf 4169923)))) (.fork (.fork (leaf 4186307) (.fork (leaf 20201406536) (leaf 23019978824))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29462429768)))) (.fork (.fork (leaf 30133518408) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (leaf 33891614792) (.fork (leaf 34294267976) (leaf 18859343958)))))) (.fork (.fork (.fork (.fork (leaf 20201521238) (leaf 21543698518)) (.fork (leaf 25301794902) (.fork (leaf 25570230358) (leaf 25704448086)))) (.fork (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 28523020374))) (.fork (leaf 29462544470) (.fork (leaf 30133633110) (leaf 30670504022))))) (.fork (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 34160164950) (.fork (leaf 20201799800) (leaf 25570508920)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 29328605304))) (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 30670782584))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31610306680) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240)))) (.fork (.fork (leaf 17651695740) (.fork (leaf 18859655292) (leaf 20201832572))) (.fork (leaf 20336050300) (.fork (leaf 22080880764) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 22886187132) (leaf 23020404860)) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 25704759420)))) (.fork (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28523331708))) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))))) (.fork (.fork (.fork (.fork (leaf 30670815356) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 18859671678)))) (.fork (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 22080897150))) (.fork (leaf 22483550334) (.fork (leaf 25302122622) (leaf 25570558078))))) (.fork (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 28523348094) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159173344405303521547842500169729,2795589178279578608743152335584827031729545696354209435653,285803329829589708179498105145958797323,42512821916204311943080085215842473,147385979050,319035490701483669138864181300555681969,32453915510862602248068972507795636,249914985269416724659593102111327424720,1785934792839017557938628384321845416169698,334986145461851586930232759772161773806,186104251976621770942652866670885540083,334985658515652789990457702792176603382,24340595129364760496257937382445312,10397347780615468719630871670534841109873695134828451991809,43242988661935772078342186262139139,32886730854116157514563312765433374896712696566022,41657524977320113908159717963498964063937754140938,43162096766047774152942870219264267,329669314667782341296265542130132848908,36997412993723310739679069849522446,334986226591506927531424742891830645009,138792112402,281815159094115033863545688605492252948,265863855385792035113829416911774421273,265863855316467392913848121517423464730,45110475893359959425771834543509798,140940972327,484807885930895959371387176,142012158249,18956766014729753014549238258026635348394119483,139867361596,17886460906318345687188853634374398122149548349,265862476033365630199739766799394672963,43650142401897039155247632450916676,146314006853,43567507215594198805125342282715463,1633483645677465335101701452041166331973960,143087341897,143085310282,319035490701483669729178021450933604683,3347527697054309484932488565070,28485105885198946079056,2482854357434467581172826530653520412283217,265862476152228425857607645678338052435,18418250380649432011517205115310423,145240330584,147384406361,200727544564406592507241439458740343133,249914984625695158819220811248368882015,18824324424095979590810715439763810,42837716812101885105776616469959011,35375028240458303131217322478014827,265859879558094800544794316312158933363,319035490404370804974719485047160705397,42350800381901707335984980167823734,42918232394773811676058716882440568,265862476112593790500142607371321479547,265862394982955375893460911582316335484,2613538739826554216375616409903186559635837,184774861394688238846486656378275467647,249914984625692740376979467482219417984,24831597080921250002747654090261136327563816646940545757978288722680099181464354558345,203420443286906880022616641841146953575415025635554147917260372451801951827612796952514976,319035490404374431752070216153469817250,265863855316467392913848121516618158499,265862475864986437616253342092771201445,329668097554835395487816211103621845415,138793685424,249914985269416724659593033935431438772,111011352338857608795665960160955084400383696008940139988693944556654379811807233865673213097934328245,111011352338857608249201395947051855534339187985207250998168628584627620303066718061202179920371388854,127415732778812228020800043535189912702493837854079955065628684760133301411860258248865751462564073912,12883694522326669731235053835919391990884267243924073439541847233764509200748608847016269776949689,13684689660797011108482156103916288581809759906945861094218388000711030954757135606367081514668474,13551190471051954198689692402473825652878617432485131810862271437470705624384784593216201237729723,539375988949505290414860542150849379262792290404948614375036102633979305373538186953205342482261423981391323362496956,38332857554309551075741180377248515063217832051976547015214966548095658837901667722091558357461321068861092008381,4605885060914631621773831397404093754599441818106349843207607428127420026799833615582838429728898828932223422,4679299418448637729042810780859609837745598832593417769957694111437738797275340520919824118745597390898074047,2081975610578576322743265454807348445400106752215809411917457468846763059290120171642627297728,314022468287948720343602838870441359694331458655070440419274179878076057413890737108777548324757401027860637766128065,4679299418995817520777203817115785784921903731938209612928707954515694303100612379192972624130834826483208642,82160985365846323783935298185273523361524534384575722033287628,334986226591490000208748882253810766285,40242836246227191659959081829175759,13484440876179425743793460551766065933420292288294317371415944473510278644087188317786637427282384,30506655569610208934367595385622995,184168743150449764029975468500158152892448000119255,145237971416,133428187610,147386044891,122688147932,146312434141,30507200271690417942902501638148575,186107578935543724132006104037534732769,4991675297235271593199790232034,11182284813075556605964545660575170697285347266140484145636,56226414581983599497709,227315349923168087008782106565758620143,40891804031324567594826765564154353,291121621600902208966333579933303640563,84776373077103231986465578079568327562106046517751,1644372681581184756166685124323950216024571,338973910638288843731310175021873172989,281815159004974888406578894859763192318,271180036964489387983281088936362643967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 338516454110431565322815554813989835973274681175620118779763275124047245436461232153745989596238324915361129508999171338046687709313384911814213696839782231078145944013742296161708644803001470784970474823032462603016606902186505623645543428752580477439957830802047007886191609195828525201999649382740560702464221012631352762947691024496527305028026445328571576711649322087468584068608827734158971613690142812421631089146493712508480018707195033218648475328610279045713542628535965910925789668413596326231094539745918070591358818250862186454297734852613115244175008319719230256370495762695105463121736677715384359023917781263174301347718818216353442329613547322125184864435206992209282887917895146854751259900176245738089115719015264087520526692106508224030833510673128316060522254715567936969098573175267151942285830164851091975223625527725659062634981820415567722735213512144807401680375072366184720803280822956464463667253941130096279778434678695122616619767659519910560760723375845970419086674287855914337656828712084339443323693315952283561054540517344692389038695321009113029085535005158290387022193133946644614721566510574941570090051811985410645870007592036099485255055952249071678175613471642313586374083183241498190776749106428577426679152224339274144075539639003216695624102418411655761586253829956713027002343555379384405992732645018884550245680273186598348664583158398387224095683189614216209961065762122920419991093084211761045616352578936633364473686609080705226929138121422659519396790028711272957109003329202643349351350223342712731662841348226296188364817844971097486522894158891989955275527009475888453815700914980236840922746223474644532987028582509338871778022432828024498172426203072289296666171922182510132416421841223130529883767907507322291241594752830191692425772268537663291365340930861263412933455142332273418873557854193555699895517304234242124547069416998911436532735041435554112649818699699429666148016503734620016950905553364211424594266900523643892586519486816607209686014326912542508906724424216016216264569157107924780927694994596833498121930080571192636340536882603274885035564133283526388225126645118762725701483873420404801366024456559221323215695307456400251196317455862346259281850227124909056125335089946969948896393499640845784035897969188984558202896351149726096856480326949922180672950042674660388629090418611971183433649333872041708100601661036875092590436353323303751191454638795178988631823551340333283319045853267287114444464867331060787439551930773539511231856072521952536008983987081390583227529012141286203904762791254354848063527664307221628372574741640050847865150700233817153983078497597497840140835912778246097435411113468831559872679456020989717999580194238441055872412363525485410185803318712539205716517028505126986994293958304869397243042554867774237345385528922041907128352305289337651456955625002727276969618829666146183804757848378933545483861181768232413741066312998523442332978973888097538984961200800739602267123604532482855396144017946850883925475963825346733527971295828230854098790353488861557347152589772069589010428670602842934940438682244411607665805308700460567158728825764799298271233946152730165500957167278354661012504995496568729703371252164573316907793712102648022244177925748059113410638469069096194679845248594076369371773980563064742119831142794090)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [146311647747,33103031866897103370584529874162181,148457951750,40242836246230734011422724123496969,303082807254493345407579024947864146442,281815159004983351034890149853662548491,281815159004980933183250920594776265228,319035409274733600474593113404538360333,18056788124947623837035497030548776018437692259006591866757338627708947599123597679103131081249295,1211770538553925095203198299637225805169927689504465330956849333062061488050008913144986286018985502183952,36997412994931793837440328041501204,303082807254484882484119864774075093525,148459786774,319035490681676628510171989515533554199,18457285694182794477484563600455567039925699356948464261122408929175613797707467782232436472549913,26612502229794678671862617197515291,147387617821,149533528606,186107578291787098114609321638642324002,24502240267035117713557344344019492,148461097509,2989194518925966947684246950778023778193960,265862476112593792714022118791179670057,149534315050,303081509170366727872543827391292903980,41297521487585983065686653573009967,2482854357028740152473763949927351749710384,2177945404152109054947954768107927327216177,38944762012252738341072510657761843,150606221879,45516262685145530513867681840501305,329669233399483760924209078747272843834,149531955772,2177945403989849778118741404711951270416957,32453905637567794908869738300445246,265862475864986437616289366491743654464,147384472129,44542310883356645489690779599475269,2674006099871630507778622296646,265862476152207871757418897952702206537,11285489357459730314209831646181023540432605775,30505982130226771147785024806064722,42837340469862738669863241236419160,43486615319706200879726026239840862,18290411707001473473646421657844385328921841533277393629416696467577692238471641792354093514625636,18423910896746530353796110514479982336084510565924684427538386568066580971332931826730528645059174,45434994447018386152554990564086377,138791064170,138790277739,138790015597,138790802030,138791981679,138792374896,138792637041,41944676733798531495709248820712051,41944914447302065171209562179834484,41945152189828673927506035142103669,139863691894,139864478327,139864740472,139865723513,139865985658,139866051195,42269195287456958222492404841288316,42269433000960491897992718200410749,42269670743487100654289191162679934,145236660863,145238495872,145239282305,145239020162,145239806596,18056788124947623933384466158732090566387170726144634732703738791722136955964384232195332036366981,43893531317140859200334999466349190,146312172167,18190287314692680717185185887184373025600361291653882664879028728197836331984887713479566211682952,18190287314692680813534155015367687573549839758791925530825428892211025688825674266571767166800521,44218049870799285927118155486925450,140937826955,140937761420,140939793037,140938220174,140939399823,42593713841115384949275560861864592,42594189297145527381072347183256209,142012289682,142012224147,142013141652,142013207189,142013338262,143084917400,143086883481,143087080090,143087211163,43242750948432238402841872903017116,144158659229,144158986910,144159052447,144159511200,144159707809,144159773346,43567269502090665129625028923593380,147387486885,147386569382,147384996519,147386372776,18323786504437737597334874743819970032763030324301173463000718828686725064846177747856001342116521,44542568424457712653901311507501738,148457886379,148459721388,148458738349,148461032110,44867086978116139380684467528077999,149531628208,149531693745,149531890354,18590784883927851357634252457091164047088368389595755059244099029664502530568757816608871602983603,18590784883927851453983221585274478595037846856733797925190499193677691887409544369701072558101172,150606156469,18724284073672908237783941313726761054251037422243045857365789130153391263430047850985306733417142,41945350216704183943947613135671991,167493600068568106667903728027558974136,42188679704785031652210304428806841,42513198258443458378993460449383098,10385237520852339916978207857152699,10385237520852339916978207857414844,10385237520852339916978208663147197,10385257331520041161886863639712446,43567883557833345241038717516255935,142237780994484404413247044098303464128,95714800934034795188991086548042126017,115653220870808533282548192456005915330,41946301012693421259463800241984195,43812183745658419133560577319637700,147559723867023382816627316339329929926,20771099043283620086169228714021575,44137058832097216925039268753052360,44461577385755643651822424773628617,44786095939414070378605580794204874,45110614493072497105388736814781131,20771099043283620086169228716380876,20771118853951321331077884498940622,170158547114699101871142249806382699215,170156843362579415745898321645895422672,170156843362579415745898321648043168465,170161792300235686138410081366589772498,170156843362579415745898352436516950739,170161305522405198498319906632558711508,170157411299761297377598508760310223573,170161630040958856925046689788579418838,170156843362579415746006443225620615895,170156843362579415745898348038470374104,254147413400705117522371271338787652026380218464019153369181893457566092328781696714937050,13551190471051954198689692402460337451218712891716325682213616278888474098121000227743312145552091,22718210241905592385379408646771421,127415732778812228142268729583140989129195827914775307754289412250314853874487738533326486936142484190,30506655569610208934435771281085151,14280401111625964032904256090018528,30506655569610208934367595385098977,22554574302002168114535991966012130,4654951975344502349295367426787,4991683760158820860556136420068,4991683760158820886948710453989,4991683760158784831759117456102,4991683760158820886944415486695,4040897443361007893925282976488,4040897443361007893925283369705,4734189810298395324043813130986,4654951976229946064833425904363,3763492480381300689683561190125,40891863459698680045194428683129582,4318229862674610502622679536367,4318162162238362223233834029808,4318229862084260642467617575665,4040897443361007893924746105586,4040858754192879256252285457139,3704068939906147500674023887604,3704068939758483449699226030837,3466384448821147227396076671734,3783299521305050712456902415095,5051104882929962842485103203064,4258801487528998338447463879417,40891804018024022215632043527377658,2990996125904086208418188563196,285803329859300269122347231743537779453,2911758290802637288883922998014,4892646137688395506226247963391,22717160450618391376939224295740160,3387146613719590219267166638849,3387146614605033934805225116418,3387146614605051960198850876163,3387117599499919468166973690628,2773092081736095763897082188549,264533085590115235525574396691014423303,2773092081736095763896545317640,2773053392567967126224084669193,3367337155829644687171580990218,3367337155239348876812875338507,3367308141019678125712682390284,3367337155829698736964179202829,3367337155829698736967937299214,2891948832027175977058364953359,2753282622960706511864854680336,3367337155829698736967938872081,3387146614605051960202073674514,198068764460375793728817864608751653651,263201099008357228967589817650055090964,3307908780684086572791647114005,3307908778618033211142551573270,3307908780684068547398021354263,3307908780684086572792720855832,300424026853304950734035560866265568025,3882421770796710636236935664410,4952064843050818288247934423835,2654235326722504952678078092060,2911700261182596077374702555933,2911758290802529200292499755806,219339008541363719832000028015075627807,3723878398533908730527935632160,3723878398533908756916214698785,4674761433972263605541853205282,301753417108369113671978021957971153699,3723878398533872701730916668198,5031297842006212819711761978151,2990996123838032846769093022504,2990996125904086208419262305065,40891873363221060489675871935042346,35375028240459041073037864898007851,24501794601365354023634349066752812,319035409274727554664651217958094246701,40891873363218994166107041290752814,319035409274728764623614601508596749103,200729086443508504259230918422594786096,3723878398533854687332407186225,30506001937267399695828636403503922,33103031856013376667035917302731571,3723878398533908730527130325812,2314058351407262288957045766895437018043189,249914984615789220062894583661262017334,38944762012252295511121753501864759,27747237664542397488160250478138168,32453885830527166342785339377587001,1633483645677465335101701434026762185347898,38332820840413737197037935451949937176028465226577421471917791727802263012695604317871122872670949327426051117883,225985959678008653015776373916385317692,281815159173344405303521543441232433981,32291636424574613711617968346075966,27747505066844438047967600447820609,364891908741540593091378091121184084802,2177945402285968901788788544664274152723267,38332820835929873077652084352320484567636809434498145593122487071947276362009835242054066568681697102854024074052,22717497184816186673604562641916743,291120890849837898483458291631384105800,18290411707001473473646421657911788487603267141536115005436999413354259056862665612204747868607306,27747534802792970719015794819928908,33103031893493618976058963810030414,102823138127,16876708003264511321536722106848082,41216391921714895419078755432960851,37731428802841881376946224351223409455425696521825831323976484240586854550176517492717294962792943959067408733012,3836087548218650282393803440915119821295817558,41378651200962255605637966211027799,329669071140206929202052464347744572249,18824324472458768444223765541557084,329669233399483758415451884722773824349,1236407730717880947985382237208685172022446226188388287619232148319350762774549755315202893897419337503582,463035414252748766247490401,5620435763430931010193567583939150291674403683,55639722121949175288679,41472622673340239647593,38133455720958694374519808792925036,5051103672675887547364136162157,281815159430835933474880638422035305327,199398154735197429860928588432487322481,40891873363221060489675871934518130,37930847710032938406772,2057531178862562489708044106546435907467489128933432086243993635411249812018194802479341245302,2024938603241210712327748975531885856890665634634777106233815388221579711221981415180406887288,40242836246231324307233082829149049,36835133924360283479665662222242682,33103031866895037335248278162510715,210378476503834568347128700,291120891374731728843041253739219063677,15659525655501925509137795014300545,1878272012945127714116420885966410629294959910290829696188013275868064257639021172335202276227,35536663516926800193909147859358596,35569628373830396744582,173312599025509988043180576881625743890375668361511217550124631327736347993332741229131338627988130182677083994854532568909878155,291121621571191648023484453335724659596,271180037271510610378740736123195364237,15186555545428900913817186612883440364440308057089839707141001467197839842605861940009775776928654,338973910638282798364108107758744343439,34239074626772155843319758445450130,34482394204079429426728637911274387,15553678317726102068148038279192015274560037587252845184849781768837262435850554020144069575447444,40891873363221060489675871935501205,40891873370475058129221416012977046,3138748439698822351143627207897035612669799578315847209879,2572472061116936473825677055311007989377062254787619006534117272750318901827307464460483306298191708188411947463450563480,309095714244311836926495889516531127034239769924395661728026980770651123425706561781177995879199120309590374128030619,102822024092,4605885060914231124204596226726586696124252128788137346464373795897577546682914722605741875192846920142295966,562241828724881729028881375332835290054229996189958163194899317983628747445718776764235322168255747462048,33103031893493619390405524838421409,4991683760158568623784039519138,4605885060914798499840555287534038429303214982581205911830172847439009176281635390160040918460754786576241574,32291804823107943934244923040175015,7224068506856297384,1393953441662098615894069891584494205801386,32535520577498810541148374779827116,36835133924361464179372770690438061,2700651024622628278235387434921247276274606,2504637082432525656116913580300826929664943,291120891374731729285781130300509328304,175755920610967310222256269048404811150533945988021,40891873363220617767842298336121783,1959753451998507157567158713502785755737018646037467146213458893842239509629554640582538171321,12332794539905621135675576866509754,41216391921714747845126165756548027,271180037271510610083430685961946895292,2177964679743216948405753035524182314062781,1861975725134451825426273320459135604006548163141502206182924152273229207240914478685735097279,40891873368057206489992157663499200,303084186705935610504063659309661426625,34238985495089327422093531833013186,2384862337355084327948913244981289830519747,40242836246230734011422724123431876,30506011848043777960030401059361733,264537061606031335744268153004509729736,41216391921714895509150751201825737,2073827466673238378398191672053710932755900876082759576249082759006084862416301496128808424395,13551190471051954131982592278692853458781639149369932275978269172362707524298570402001563391890380,354244615838900884223001227105633670094,346269247864191388985578384743951602640,871577492225659059372849992659,40242836246230734011422724123431893,44420084001860984345562,22717170368644487329783666496934876,35537307324328882912408855878767581,20121873694116767672762243749450719,4697647407376391333428447505953898434516618635024533552152162979050574996578191418132841966187435387009897441,5358072899601013922925197595618,18056804426209638359703753029997375382864869015581645543542717893902740757028209859753119341614052,1622578653845400609768539495039534966608869,44715231907040337171434,55635704398676391728110,35537218124944732582975341588059120,2052663662457508831772698555000228262548467,311559842900674065392835398864182383831513974950666350002527411540310699803172161445564156683827093800310223516734455,30505982130226771093697846395573240,29202602088429140412316443380614053867509231931358697066840111462044493646267836535802,2177955374092244187550528059554800274510845,369546153927249896139770590396387693566,167496683272188095479549585862881055743]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3455724335858805504564558442500188153216565181518633618332952517134137807860317524812830892751665440036133108835793578111207214558538010019769232563279013978583012504464720923132441875698141556359985986315651777400154306507627490751611793355781325292002424355980232922240692249545397322641876333123207511086303110405993852955728182765902359678008830605418142107324778750398917833618714215561896047471282318351685706154318723796115313968033086975102139144549223758746122635768772388067932685129167778391322914666566357731873688013396232051847932451835580785696855103525155120402015849203584095435590954970912982914065181931836148284975311520830028651234960374014966801497852098695301875259743758449921087432926996097158793861139474197361185957437280409111549495899766764239304545978906368322452602336034559338647874013697589045644726238169930193750895257549376043218792185993178385731988733679942146427372484960329608583567222016339501241772394644103178769056643116408636586428303844401265477515902536630564599370748463279264451105234972708616713413261468901518684448551007199319308602468502681757395152306073900539324628681011378948948030926336274884835498401924137071841537209886419351977459302274061707159651369798698854851708008568158843514141164711218546511827742388806872878951473285241606963518942660768980426803028409399809833204404308593252879684554232367732166541124082882124476721135880773042412765184301786779243848567720413159633319454845769584659559157017055563077404276669486537830038685679891968702903150452480340477878767204302989668857159018953411747076594783267385744285965790592415952285174613820500809012212513519169045241825412040407841446371758625244038530519651041848971505904184818216072957477318884927006596646087148104463213582300880211167608196092775832702743432401096113451831814678714448131926308248213799876207492044167238801085816028732604745048397574175362454386402826000529871936617633365044536221876654536476269032973254248168324966140698205634095995413007190051880301763093922732513755075072485170942364904752792100677105307986834639749095677925676798258569643605000464699101997332224211693438360497593939128827536942830310113935236692034574725243295874033307733427458853407143496857298501747473653391085109131980922029465397850432549113856322705895598594481576662141322619138128953733935827578723845518675829513129576864368827328027898307177879235434811326898733597598120236818442106920662892551713046554464564542842463378384720061070887361609367298631585659528206597950520988844148485820849595566112565924536598146564661335216877580292357593676367746927958239915329023501015596406840859046018288983418567471268204139753783584909177353675005310590933829611264449888876581828299260137699953972212713597512516267729995597783364521775021670583936507328075788730606626774264284319800712603876768230640913266810094830366080468984118040153361921775708514549933881247810045239497081502567072266839212447972815166263773215324340425812619866035172262881479948002033717909996861134960397554337666732310871031059544112121930935084775659564678395073623979129336798062878847878824129415135413463286801877328138828771786170801837738563970164028642826016197122868476086558933119902424195849153210823080098468035081622831984209454136646961408814755447858940880197251914193343753189447035307826181184887265535868173963723338008537653955943281859821746599456770812109987803705132696152807680430730566855824143076046745930102037308994345932931872257665592972708006756448261123783383577783468352771890214381454387148536729371508793062809568683679862711884920799892537987346216568170299079539273083870132649631736417871342630529510680149315438160591862675301956301912114749268590327636497943565719757892283594496308759937687325716019990475532614628086987052224833698157064601839051648999642621199009533324307552254912903256622217239932820027517414650422955872340264380223602771748549487589312271619894382507068204291849000830429601700276800173388261781570814429981645155381667824052271744562716216206112978084694434426372823334756232986738507910543305032489982045642396286951083864396455936440715832156764862845968296051650345952642785376470121820709960312362428413803429987021784757679203806488442244272818672192047569491972976349391500675702012222258800702745209702672145544052846858722728584020401528222217560076793077884956081528033283238387127128607610157749286816847981477916142715255492479957412164931082)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [65841795526062657521345281024273605867040074512322828903202649247311926925480735712061199033479177732103432836097,319035247015451934377179498607323124738,164838389539899928650383821837029544965,33103031856016475846147687948915718,24340595100350540825506837190480903,21743495796511498496151558281073672,3367452003782562126735776289801,1898642372708487414461692189420206039734976156848913436788059239123233507598723185836120609803,348265037206907844846912664000298030093,33103358710874244175527688758629391,18423919049864639442171052311962510224040450007076036353896978805106869955542700224375210543420433,18423927198008544780119920514231091588923155490933386334931971242270661443250220598264308313887763,18056804427204892035129578613534735598128300654159572780927592794389885877721448664808988103676949,2613538739339776394350457057030856751715351,4605885060914498122584086340494301290898053275070753002009741416063970200545541392233640334281221626833409049,28595518059608600077654111534731704209183479794154903466448920084001086057141208880157,4040896234435188279295571399711,4605885060914498122584086340486886073616626988265828473532729894536618717087558105607581889699522317476434976,562241828724914321604502727111120763049078768929535269584714344492798424210463681825054783413658017338404,3763624253738522689211404784677,37731428802841881376946224351223409455425696521825831323976484240587166782390691474370800414186995429412358853671,319035247015451933934385583244255958056,30992789678530975436446945351537705,3783414369405650202001242264618,348278099692785807195385091746758464556,380176407275923842260080016913644009504578146004177968,30992779767755925355850484384502839,1796857725436021511875542372921538752123961,30992789678531418158304720286848058,30992789678531418158289324976575547,30992779767755925229732102632084541,319035490404372015081094682800634729534,30830530399284353119650688324736065,252563705030937420756178438757539025986,40891873363218994148061856455693379,319035490404374432932769940856003105860,227305614386365374835544676479433086022,249910522426246831590897836140957570119,2482857681396932593296603055000183994848328,329669071140206928759258548984677405769,1377623212093587274734824310552250469323850,4179574539400897930092743857227,329669071140206931710809658372243592268,281815159173344405303521543444453659725,319035490562834385624435375843436401742,3763566225299181187015314904178,337644682622688424011053025839210468471,40891873363220765341790485939491960,353595011656118440685056017081438377082,170160738040838447601477548916165317755,1377623212093557549664262436495120904492156,2613538739664294948008883855871606810219646,265862476152228425857607645679952598144,329669314529129430118718006656287380609,40891873368057206742228921168336002,3763604910925408855148904453251,3763633938869511260075741549700,319035490404374433523083748017005663365,38944752108731390824156412240729222,329669314647975301553089130066223830152,4991682551232749009157282829449,1197372493953162497846776390133162327638027788209362058,6154882267792998118155890910144099388672193548376363832461,329668097535028354859142040314178966671,21824526406976074435153575544984720,1312278361630151985358878050153090410878100,281815159173344406041517418174297150613,281815159004974887520666802760361186455,319035490404374433523065733618496181400,18423927198008544780115397385745267152562208855361695238377365670247184772396757454288315950306458,6154876281482291610777537947851024582776945037676667802780,4605887305034509472163567250107624240214500706530604977165282405306737387146825229775725846155015499551347870,311559842919046693973810636147630103913649483403165626201904021035033853731980667962769820722799117525627171204764831,37731410430213847281066392763248428593046846914599079800784543551104873465052070529928954575097548865916793001120,37731428802841881376942149283410018087502020679886708534474989253869728828062451227241804525479925437199494419617,291120890849837898482719613321364575395,36672854840491326993900825301062820,41216362200273177183299364752069797,30506011840789780032221487159350438,329669071140210555979295098069491127465,3114405128404368115794575498863618333190184312272526316714,18724284073672908237790273804196636240666517607110117698451406349348767879262273738875748586362028,324943386143258803655544170696436461086421891904183803831433648044012771152335315225785613926942518592598781593200762148962702514,289792069037106485731966518923478308019,3387273555357886358414428935348,2991065041759606170366186558649,319035409512424132498784145951800956090,102052336142539954041908563716643762164408726757334972428719292,319035490701483669729015869874115712189,124842764746382058064988413668856051142088022912454742606236844135864339876479197493335235,2532113324055598630829616905299746484630350310468301255763054460627879555851884730323062915823276271583060608982161298628,329669233399483758267625693162247820485,2991152077334816495581725660358,249910522465864539920636756203629745351,291120891374731728843041253734924096712,291121134763646972663086341101939528905,265865153628345960063431576791345009867,32453915510862602247805089448629456,566724052806717482562229956599932217908125143805926736870980616881507463250201427603317335416207623853266,16876708003264511321536723452794069,211377615069463466296994898277768362237012642101546491314285852772682492858036401732064472,30659603757598437215506039810731693047491037060647801707778970769348671860171742909658,573443287033250895193841552804865111749981260233920032201008952582634060190313861912682972867665248916699,1788642429986410326320498685966941011955048679118693488715730888094858617144382814226980803805,40242836246230733434821234062300382,18290428008263487899970231657595494581760486458286095536810281141781772710388930563887873183454432,38944762012252738395109109116441826,5422347146567455971,3387146614605033941402294883557,2613538738690739287034784303171655326242023,1959753451998507157567158713502785755737018646038136261126218615031747643215627312868671100138,311559842974092901595939892622006325029431251985371990264024718100877104079253083985741135877112905289520047800718573,16054300278771770716317745886754254349735843340951391103241063352991648378051008109531089491989744,460617562613519507898078451,1365003079071577317457758001240426142844150403746632949,319035490404372015081022607610384225527,281815159173344406336665323354186847480,154205377107748482235690693591232156921,269415772397458143863466829732639541073837354066744571,22717170368644487167647482841928958,32886730854116157352294127580202540085207434892544,32129040406293607051707741412365571,19216187475055816618956941394807531889866822224533521885623820170370848010,291120891097436787706018624986838406412,1383068395146485173266904384701846879933711,170160738060645488230043681693063648528,2853011780385303424781479387309118018884881,1197407569992621785689112292567490223501408153194992915,2943948836627406061170542579514286872836805909,41216391921713714539212268707157270,319035247015451933934385583242376910103,30505982130226771093715440998061350,37731410430213847281103065379429913088179134835730494516788001208570956253396986892787433132367618199631371441449,4605898503757886592828955002818240477864460953814906844716962735863876294347536394884830529174619547635291437,2744207168237486049064498741149582776046895,27747505066844585657968791237891376,3367337155829680722565669721394,30506011840789337310394512240809268,22717170371062338806867940534883637,30506011848043778176203183173145910,314022468434770710982100501872720451415374014942874014924130011440046229832113008098580144763485511550714017321850168,3774540646489700454881276798432494819502846387959027299866612064163129,291121621571191648023484479724003726650,41378651200962255659681165497799997,4199315081582879372452476130622,291120890879555712981062928029787559233,343611360027678467343618696126251767107,287035379377825639162567237459743413130244970397321949109309947047414780246819817584953822753485143908636175845765290334595061062,4040869635853421361221945824585,33103121008251486048833949443691850,4040937340422406845862823630156,30505982130228837183121280275846477,1377623211525759033995091767008111850100048,319035490642062547843209503895595259217,41216362200273177273371357299479890,329669314647975300667699521503689708891,38944762012252443229196128323900783,38944752108731390950257203954586992,265862476152207871757274762973417051517,40891873370475058345429382498850175,12359480849659569049679270142935860484758493690443663938969,1022711928802361819668385084775269172764097839679032581768663894459153411502750909686027392504,6794722826804953067073404186762108808297007730563122309073701824370169,30830530399283615249887734573471226,319035490562834385624363287459046364668,4318240752009160271842098419197,41216391921715633288841703815026174,2351393827863147636019750809270218040362966797494861414515970600988624026943302979001962943099403890608051637228754850494704079345151]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2200276074822487894478502203051822518984389266309060810090370412500283556117313526526079862753493087703360214182534176313094934209410473928652783233771018910306860980222160492465684628057487034352773501917278784561655713707759123563764013654828888821944040846628827839092994702549816835166376511677006742971041848246745789822465300138184928314815853679791183974729938973506922264078117079244516111105325952121403314018026979161462849616607222564873357192807291488273593440896370964989968245224567372160492657646914736496893270692772139099058288299815657943025726483967606615311873687198754324363520892204353875539569424025293186827807149925511756785406488293412446891958313100604292341282244327644533989132766901290430054171107468664983550653576749379790454161311780185235438582714727762230071756417792895138984666002057131075172371052155735143270512932177938748458567507373895610060749819968949336294223684021371780175506678641993271456340102697676780803564078331542290568817972757909226756164749044405902237652560309920538639041727498117004232893259284984036334987143196780416643539616705808188980733483282235614159455486355675789327043252126208898946051656309394050857072534727880506056939117271397170446971938267726958926174286359749031258993009994736405753551889966195585141683413047020518354768284345236471208505020037889482219671543543867412680367740740673764764311406339745132384043033809771661067910548881999793121325662756984639692478984774739410516305535308661714012057627513765673628763619350151877820789508861910594109727081668216556144028099587809184021178567478136235370940008607092589696662225507809811201064512949173991500822405715234724099847490576135552613159117824509901642921175805553345309413988715032485033627886771143381934370480758405315532978420080999578117599679613223923807384927640233113334581839263942218366266267102754277888626984575786013322681925274013089659140460161703258546356001710962056308500925244374785580196491621797112165055653654154829985351242698172784662497615832472211755119929925810000587111354691715962685870072900096878875438021746675282454365172388437703251767280284748647091704487208682013837844802514407639528126470269857202920435759322617676491590459521171769858454392640349800890920392569286605352616105139026149872629672776958608541437399729234931428289050776780390899107840062522235186746008480952615145903041820874869996590901250216156022851817066730404698758086289350568748672341550066514948470838342530269754800394584553640190514896685945758620259326833903539429565558202864557993980908802304033523777604165543662345299253317665602433145089047001420167991806012129975792866577339288934863283661825349444111277806255680949573331144108188378959557829432029352220763264531991626786350706536761641236014664378716515985360883685629729709238902757196173192662117110835781348355741368740277740088933389732244459341967042118044123057075182810547122353326843299832041834755575273964901973007133992344483465674611938161577890856756844763802789534673424921881992112926967191963343897955883614835034719944919025166034678199810254043052158937612580669288377315403556495501449722747427440987125040773721414078493451358846497735986317812715642810932622835085588358081924272388066316084052678653286178645845131742857049061511011071256513831289995728026687888653389163616234801013447012626587084782430299560188514682963906021308624931736897247291738336483592980362061776179080639348281583306429413270776359225554966693771008127475708936743608086241289959239192538)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [35038498459207231343086820978972584610625606737954339490882561895436374541848122263788307776324398023192005627738771048371713,19899561474128530762996693703614806089109371471702880711318490206996744231359551406159160154617966098821385724452050000041420872384779780,329669071140206928759114396404884706821,329669071140206928759114396404884706824,291121621571191647875658270575586645513,30506011840789780320482652052035083,334986226561779439265341267504082130444,312791155594331552211436887085272615719199808790335593370342909917425355148048787744485811998933667137019395353089554,249905167909729171452120005061897885203,369545018587740310148280724233217185301,40891873363220765341737707232859672,33103031876568657501454156169385497,9318698385400591329472852792251466199440595878303808656951,2177945402286038239729172541724987471959738,4605885060914498122584086340486886073616626988265828473532729894536635050641170310653828131680679042350585627,1508710343888484468927400605770832959914422920896255773,37731410434693336765470895518351008024150642570697489462741352028250041938182105102305209979014696836501352847163,309095864752880691693097405733941887079692806433814540615576915421757463120879760900027264386699013902939445371868988,4605900743502628770633165135168292099768315336403895601596190901504127054742832586843115855937361160203409214,31023854174890761416303438918261102842486488342970077868013685596174716413647719503679,5458375943586420544,6791441433288087361,25802931527034114538207385043672895780885019963017452904649439745001411147158721664834,231767867762266530085574903354622238035988133194535122498089022069793960532702476427073351,1743213026321420719620910225225,2753243933349874037418138638154,2060145019929749903983484868427,2297891170954439494140212549452,1654198055548334244626781284020123713230180560225821811032503317611275363957521202592254269261,239227716308411518257696304173990329282635628829222210420524981726161335998081867809560398,4991675295168948024369145943887,34888101789465364883099027312449360,23853123972658047252904718855411537,21905457970150020451226353882208082,23690844888787910067430565584410451,22554891247294107817265478655645524,198068764460375793728817864613315057494,21743495796512383939867094728939351,23853094207694261821410492064831320,23853123972658047144816119916894041,219339008541363719832000028019639031642,2990941723799463673539741554523,18824324433768419273541642602256220,4991680133381109779898933352285,3723874771756197643273661880158,3783298311493228867758369249119,4991680133381362016662438188897,38944613459448024149449728915937122,5031294214638314015085836277603,282477826099519322382451856049172911972,2183405872272065195814129821241840923580261,30506001942105612235917321215678310,5120204632899912386988392814439,5120262671966055852052971722600,5348166961139943741889718916969,33103031893494947573977835125315434,3387150244481545789673023674219,4605900743502628770633165135168292099768315336403895601596190901504127054742832586843115855973407555045562220,33103031893494947519934639596869485,68633035733017789188095871012308995367947997581782002343127358148310665888447842581673285314459211630,250569294733582621066003219586406782831,68633035733021767773987149305556733770639498160343660837977825251480792446644242125230348454767105905,40891804032532165248837301326059379,30506011840789780032221489575270260,319034273459798214422840296787445553013,562243469697007640726190796242460885243354624297980099068579973863240656067751122696742963186466147538807,291121134763650600325988900527522125688,3723878398533854649948206536569,33103121008252814646752820758976378,319035409274733599146247396112355825531,4679299418995817528935294854974357565433162259102885626456228640762893538850535325032449034906599242957592444,27584988290024277386234661385181053,18012661604861252785232826701584254,20445897001630270464141534842558335,281815159173355286373893949836869506944,70000401249176134667216986426375135711667634305898441430787203877659029655848967401541137412622129025,184168743150449764029975468500600982836608086251394,32887667528986589827083353238847600211146114701189,1508725689611074948358682919015530911812638283670755206,30173936534542004947776174334025813320830435350884766827466017666913945788870440785803,27988434030788059742991779688849354550857727656951109866057728705957678468014581225356,30902437369126653349370972549084632910821337915529319147935447320566034895822393972621,27745600419259843609126846950496414687527426802069592425901252154740315432363930163086,26652849167382871006734649627908185302541072955102763945197107674262181771936000382863,27422946905149826026989548906583952,2654235326575021078678824130449,38944692687610538143571344817657746,219342984062014344711117714778482644883,38944732301691795347797735627560852,329669071140214182314032084179932944277,2744202514559910711518225340364902214178710,490050477595868071202846282418960631699351,1520698310934886722276724148550368777266318410611955608,101249260109736450451357580662259582740147756915628093090043801,4842032544182038509449721643074348512960457922880328256649561633815474918994590274551351463101028271348834689305576740762,56245038603079082110803134756218856797307037154313600128620443,37731410434693336765466826420541432953644459249935768877332260859933621584557848622636911034720055001337075079106,309095714281007814782337029627237601471823255073673232343793970973336455019974290639744790450061140423518764188932066,13069960088159191241611068644848734033787217974322637412324,1140803314387798236269413226961272643842038358751272064934198191990750086196168346650793842666,37731410434693336765422000686918652523415924691610501995092037472331110231930455400349567970171696013403708561407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1185894567339421227455961732694141269421648706680113952149298648029035435974482112387755962957456026308015811827180152466929048109211501961196727285269863212974928549564793015444007269697840392608237402778385772397044338374967982099321026358961790501588961069719556817137626992561412228668854804319591261583721608389371955271134099781438087321957916743363046875083386820771599999823992769204356028218174315861795336689280150485523337635936380712000293844813523382956429646424361273262796232950811274759946734105553666486216852837657943673633349726252111150387872239234669977864513901078832977311989251157817961494341955851937668110647277412536444185035957719389469001353663535105314600104624592879709963952634628113059298686911031841173732927860101438361912799835910343156265415555776196331058587338315723615665490385710453377247392475636670018452977914253676145924759398761329968471831912449886331374524824261670365412687779775020656993894661099473226415346057628160248689910219077801494875497805631406225593346544483258595591187033766043606117335055364485652781621104942252293974484589277786060514677223382859581399107749754301762224762828789696136851971266616921856622592194520566604292802733308756180166116279672197401922701853648444663823531424685552491842585533871275013986229033850844512435899696960448795027399199465455724046274027276689577873090577955542229427447661347744153310665582950970602523318193102156022744583521860470781536776453678914912547053388303897504672945487196100124219304721622320813049161551252759356010350617573041928611092387629735408706801720798907860235352194902894458801869491416273112367840692050673522139762223977361726689059558963602370471086737059697332895779696847382146973170680165655619096818316990513750763687763130166807668525848551968452899805220551464235058024130145870826716161201401010293899729365280142093303933568986753932131763851601814707212856285010844602331821300606394982777498753252601797305302660285380876813790436042470236632716421520580872870959316513218219707662222481846506806132987698425983145199459383572647970348041192004998909276080315469000738559223057981640673449854427975615788806081325098369839991324442344223835659370994547899918005498881244195053950501942373752384403032023211489578937559983591617472357546973667676298310199085117883779498743723939304937720060137414856931868127286098472720574109977663355177153638862678434622578047870974054764345467335993420595834100373377620042117831652146592339206227813421663205206598081403513289106417008326440727035974375699238475081910560067288677096321560347706116046312398438175119246163113396973535488528176679063852127259557825372849784654491898505985568968774033332579654680666203542126376968362932724034609451613937666645195785267818989968474142844012921524035634168379660632761265761115838788819367904539149430052741522484114402987750079424006567548456543988756781891365713609009692677208187538700977818870427444620842067912809177555093841250751664524430757146376993584478687304532637552369325514558360864424972927254332680321320544287786468152106281252664217383534853588437353809113696457839298858570815398150565195971766962105272235706593112314706888324880837735465724631963815764858691393708049960586541170598818106606253697428112767538916562546572939420)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30506001942105611731507565880416258,2613538737392645261733671389052576612751447,319035490404370806155329021205692815448,11770583520216987660035016841813066461138233647107611957377,40891873363221060687834253123819680,562241828791708731268449802654688442898248808739566607893081890229164427929600083674734920164409497196719,4734152332860045432391905286320,27585275527173273434983012195539122,30505982130228837129034101865355443,170160738040838447601477592896631085236,319032975355870601331167012330057799864,14026033775765084450025698800643098859397270514439601785657345818021173441,1393924860663951681671003006025760255645890,19898602120936061687137970881735020787397435578519856565999996784493500264375203441849813756754207271730768447956712057701047778931120326,30506011848043777960028196129511623,41378651200961074725771479485225160,303082807343625028236126541080311371977,36997413005813602061590875504646347,30505982130228837165106881766365388,30505982130226771129770626296584399,10750184339803433020231973856791067047581063381,5003424392574385351133376192337590186035377300648961625099959933299722114056137799361587908086113354952013329499888818390,750432040316197397009475453012952981092935590003036326771619535064,1225160094983707085903699117861883165939931,265865153390661472520638568408759671004,757350522984639668594900515745288693452069733002647781,1393924860826250570163621808307084090284262,2308629782568754278572696685155660848175335,2079921483411974787832660512168465969584360,33103031876569985829172444347963625,291121621600902207194851427387314510059,1355845137446413030984783555803250922232044,32453885800301659398955601280637165,9318339224300859601583651554017098018489318199351481604335,421297581372109035452750818854424090787868489334276822305210767602,27499806500989255509168167217672657871436676290995286868370851738192058616,27747594227541633876099684167784697,22717170354137377332263135847094522,233350872909394261738658043,1211770538553925095203198299637225805169927689504465330953926329787399682213601543479553719979673637099772,265862476152207873085710572049356298496,45200159657903265592923212932466809674464296385202878583150852,281816538377197453617110371857541110021,307092543081965161488455965,1838070080016750348760268043913633962424824302337495614117085205223855923831249215,90988513353664422238444385586522492112245302499667,319034922496905529357724393042636446037,1786187987032855360948294269443178736712318519833247038892155741489310347181955414,2613538738366220733375176948666413886740823,348268039597815355338288729511734614432,1667607839188151301106747676272356527117433312737989097569657421883462800011008431,2532112090638445651435160597337694067162942550734393739277585468988948212224224289969158116229419241870926989888971708913,4422369330250823448771879523608385148907218033969805941738667420366426460855245809527605796025706343721015802,103122393900341697140968838845701551893630751853678519250756357702628820839086056700903264562298606251397995396556801250771300126880818215752908233251327]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 53042098908862978586448404334378665121282985998935144289271951891335814206280101242144092894284352115981917369490174073504908884561251377415150381348135334714311029810628281508147941375333343012960517238511643786270967660329901931717428716293255162768894597406145651114361229268902914617015451356979400655039664017546781617138098158144931365326671186590836049635431955664569713205409940257654266430359529572791408566407280998976339465064254163590527233721789046694263655679694468145366386085590769905772394613655621689491532629170909191837272291566778842513001605996226946505561623148493264291862842063767930152776704522807658047233470540941160603692958109317933797564714983599789434216005977475438443249768520784151076558767067707116535809049875700182511061657482333808779952982210745383477314533945505519172686302234232476986194416662028241730688318909837328112876241810422069987931206659512688536068991575291726668161709779779943608704196103137475160444828930070366121430650521811068293204728278883257668297905374708069725063230781163901470589370298644107359855860637267338501505611047672512391109798718104854023082287860888651081861779240219330514254007068627970382898860476936737300260460482649829417408028079579862354313024374448377647266118346768046207458773786706870301379291556895805623935448930671358130737449287436205274324820390195154450943740333203141365437335443066165245227983123680354149081824223744782828884337220468092632778488901433194047406584527334598271501961253468045685558066095851295531555271736804479352484972232779574702549640306889570769035834566364408896939049796623519224855811925887433676607577102772087246386615907672326084574531479545749251713873272945870002015690103171872529934940161096161826993565333293449302515715944906237136820667824994788385911833737805336707853834305966363932573797936162933783690393175909950395878534217170296284654779028067534857382289820218068942148982519617597931670053506606394822465133950850139729074266227077132592252923213098184603183907397896424937855198422944289635838807614079773542528292071788746152155526210271479729598471342657290878819741271162589405260058109740115234808949914191845470338151953681084862560796543103216908999012385113205655980402438614110945104701118480570439309164214233516627879321293902141687759859493422614846694670603390263014049835402167113088235719017872126357314019867304717138321143354752360849403026745366014654927464976315148341660255377441161108685634936632079191445565852321494734253525344562026998382979654113058560751180588223539287085116970434555442158170151086491507751139779111484492315596930349791567095556745954849415467828509001606213031324111570663026291124892892522769485380818599554249840478317416361868664391226765424590340920095049599823405252493900273374028279481955091451223906319000114992604245333634433032285700897874817131038760123625570589706028854240800457809009371963361076301306400193038065773714464039752162944289499151235773129396447298030533420841871315412213640)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37731428802842701729475355869657267237794796048188483437826307716116288313060740257431650566647291970113606523453,51427535058804990784136178866684623173051577926990581371542104,36835223056044292726752563427383897,2177964679743216948405753035524183924677304,2582558973801189597470701609205921278802338212185083857089635055712018403923030548708889967602807852888766469734393813742,2384862342304061605556184022110804228381423,33103121008252814376552237084908295,1897355629706485400362802734309977236453210873382702191878671734522979405135354649,38944762012251852753136214227262234,147921208319570934473046667436184790670157188660213053094961710179125856561335154496688221853139344155,1017796322169002408200634725103428685197006021714877213,11285532915596538019636173806010160633477471006,38944732301690909904082197569084192,291120890879548459426307418228157782841,353584951580955029456525739244800514876,539375988949516493513740462249622700642013962945727053991857436400768059622549524047386745554378742651425839114623806,2795589178279578608735841581499071269200339637687650720577,1312287666388173724640473214044360005786441,1023761444535974354689738071700044242614395191079213906,1851215174527564114806319032918494121466782,186107578301714797240432559398437690309,74556833394982126162268287505392595313064045703013889672042698922545301457265557410510994036335649821369955359743]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4644896631504106040760653066619331672509937644580258622446176978595315398340065614077934830241194994298665537598155354285893160774624842356351759108109055680795596035384511900840263843671129419454665780573800441618493444984216557726364182236035926049636622741188490217647866995503796088191188421569035981071600422776972221357392591197439134576920846160398139511022723662719224725577262745582825810023513932914518444296229819269096256713523238737643254886779596633846457051417486744385375075805710567046895337986874814479857616862615757504165212875053735511469113007901259742622773511645225096928340230890066047461381805431308486980158028027280885946913954887578316900932848386140850005041920250802536468617805980262688073281820813466661201710799269223451991256685875510486486400154189213174567988856647442104754250472547765421153574904048525345568781983430220217055577668725771362698346149939883658823919457639803450481294631385434809478954641056934691060756115524362192152598154885734608178056190609720747673614330738520072361007876482521515622791202260304845191812269992463063947633287959466445227538578561973475970851918258814430188765614562667350934009285499109615316841418252763078005451693151378751047178974058735475738383214506517147928683187880862780523027098989127486298480089861284606846542412494637420578263247236403083361003861707736269666890518133205523781120364747101058538212159846147116549881416395286240096621860594062082630464486828779829485479362345516161835243137933366904112437206486685064497529805075157902844430565662831798814331599313856714168852431506220435609727968920191321848648246839727904967964106548985395453955072181490332901498518805844777900213777960260753497499152987232188434391300916398570790894255408893539268342410404957923969608561033098472838335660240583142499071271205490059093836648965313475955760016910587757871796995242493819416944771573836628291321090844361497457395384582106490306075361236661767198101879054510902812005314461476830896494911740116059674619848836305870760586161229437715695177414160265804833572083055068710731555785941046302798728227403918187959474999154743772021569448536974435273904242507087190213636359476661110647690492204209518287654962261128606828580204863388528791237230339830045329080334488624594627143330163207339259723011935838171345085220803469341923412672690493697156230779589340208138547077052367967703137535954390224454527451286944119083577418745695281402648429378591724426075453746582961794809395352898981547537801804558154073763903920025761237685308613571382691656015162823749837350187378547087342356804957053798313250798327829302766321629290563149595310568843425982796679197123828676168313813842283079636072518946905920160313743995529144204454241962479966450038624820745848231206897780456540007390295742763757004014924379476740469242546245832862498534643901807074165)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [329669314667782341887047811617607130114,40988052628895968349929753394835691026414925330184900477136013322864854337691703644645816914777412523989453594699457911856131,5003424392574385351135016630381177444978656677319299841123974810372892023383457127316395372835512886894430964382656109572,40242836246231619887547615263857671,319034273459790960130052846059988720654,68633302796592875546773905942001531541223780989501018170507250734661338059460888133522195788454796304,348265037206904216298512341443082001426,265862232476082076342284162620258262036,1269244030291959321704792418636468296963987994231446549,356903639985527626072656766729055214615,2858428380248850978979040341165996125559832,27585225980556892053221552448248857,68302910255762133496815505733334160375893068835995614940666909,2852987184798959339917560711098509702798366,324955946216755194590588487059234846482537264735143714200481231740157440551090626390601346672683166398414122092943681798588079290,225978414859321791358193230327942094096,281815159173355286669041855016759205201,3723877189607836876930057805165,68633035741175382234918179753811982513532352453030896007240119086853920045276130767401094510607965628,68633035741175382234918179753811982513532352453030896007240119085524205132998143194382983738177985986,1392043343657764093597728181835223367206315491164532582057350133280069158650478040785997638693331661736115921640385124948944862944767]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 48485587868516088412622603818640265998108087041459598390757008966664315380752226282116076155442319368418234054684351936332756871342543871406657748258977190104149838315845621772403425457507385178330038929930659804965260957230031419246852186369489066026310631976308019021105201906575497266476497209751793324854501992930539418562278690123158143274444129373504019777246167660408179277440140171695426303807793555003822524112356952391422254213114390182782880643769593560583520910672129205712275421628282304410410611819115144368932922393207528592924643955592081042329620780985369920038865413910597644281204491770455162847615006174676104028031783603146771205930315752256560927331570759658516209452742553955911910808833721932920815155518248225486188782437827721777320245873986834533634611388805899083738246859437385533492255427280331330150213955312626569443970857089978777038757432511268685569848021156287239024279761682539718506391893663025224643499050019772443771095661146854259776973311358616133011808067966400462785826068447839418338102348491898555975290502967257246978713956900739624563291516064664438226699473550508032973607224915708849479674409956778163754870765108621696994298529949544125428225127027351639419416116464723970242644186161064978434815652396486979778781012881592131084771138952567865850899051909289637305008956907832454689274899246622163174941324016350175143516392614853323634982300669684782771310253377184797260427772764609605493527367921798403740972344403146054321740114836976292804025829700487005533388667529147996272422472020745071001039572054765141508522469093553607723580920950516841368678340364096807486441242439797817127765483970851048091554956453063272831945478101531353987064599382619111871894879045607045825472664118270881236645155155840073744076321119938952860536907102730825650129248451459643408903305965833728350178760859938014402942661507816264024685718732398971192712749610547355124031144906544210630076525851209473479575562292213311073952485284365517324365940739763625045389487726083352457785372124132805306567779159349999578118508459172881931892427996674920959106746236621335263372552167518794527153803301200842246277562570710514542698760216179324033837844730214698677869421634299500649596040711257602087189553665349479630586301197972829290510962608042884233559723043527927326530922900634093024980913430377129127328865603895913671975454561559068360556580696319839542452148046236514209971235807043750979355855493950371346817189955886928690702049206419524406744969287883017050779941951816233942515478042031894110591203182299159967722795792531230662393145162493693501153102284378730291327465512796365780888103856522758147358008978335045281343233023132369992060302591908654094266208696213380794181357703061291574955186189199959240375248723872411080849475665071041349750339416238213189848736996124)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2613538072778617655087867055298523621793288,319035247173919140771102373584718274154,8378056120748948026723410614479001771671429742801623047758803599307153946899187401658076921699969,181245383063859464142528046711726023663068332433028,3114405128404368115794575498863585692045426717101557882502,364229241944110232648155362155266317959,10740997938148754691748276471768332013820502823822985272970,356243407532905944832218536410596056716,249910522485671580254054933223639654029,33103031893494947555978831926140560,5124466124597794143163118841726786321368689458518045005715335922834705953941300122246357103502468961448170373083585584786,2384860347001734430674677651759696778567315,142241513373874291186351078287916179093,372869224510927031456471472890807590551,24307807068381469058846105047862208944503783713333265234501273,167496845293787693657111243157498011292,18323798731627799451019196857606654161146944382835974995873539654223712687964050188934513131265694,2236854997407933155576795537452576921777325617164058367148584134967572122497860855747265961632,314022468398061292743761653816863747064872664850051351382791003849707565011980243069732881616020099635566088357944993,1419779519067489961864775793754689707473139701451230004211938454832983311653943859315835624264631393666057662669480972703647121546918,36835302284206806991090156971335335,38032207394298176261867653713342719500945956690297227071171794812686703983666686988667923097867436552481116004008,329669314529127012709926735964586647209,1419776810638553838275551586896950699790850554300304606823720939467640649615994152081151406877543339870251226478070086879194691149490,17678427398281841240362418708867029640277277336796263065165493,16226908237829729717828490520272578,16226957768730665740421124818312901,383148002892922650286087305649073687243541895312416456,339710811823014592576069321,1383067729964322290150238304213987380174539,3383710284495082746010315822435952109475772266357795377186004917133010,369431539501621736680690307879170023812539809463010197785542341534353520154402869202556662684962049797841567009054427,22123727749190213382068843521576820494615125727,11240887863074984912197657628619219585390288610,5909976340443917542420293184788708812340355308349266075368,41378651200962255659687762567569132,5909976340443917504303351177660461240950784047741783252723,8511596058176178471362332995604084475391106816345564206201843956105083714969368334298447742508831,37731410423494065574306940323644389917253802679749274150121751234014785222577019170898769877370403989891477249888,24502408643805422017898334552268641,199129957238692059277636178043274022466557583609330748035258490724,41522631667882115703284710234559152807448981651864146373437158039851474793,25513108720202808276324815041835659463858299811312963833405291,48414526210852510768006950322363239986562634938611831073939311,562241828791708739226350100867246788135467705527807209551166627466578179499093121014390983465134115528563,2750813278714208995198347785628605524886166137940542580006206418279388752897023133220713365908919209513523631177709879143630264082318,41468604950067456089999,30173936534542004947776174334025813320830435410777786475540649526150136214512346865553,29202602088429140412316443380614053867509231991251716714914743321280684071909742616469,96427856828202430009819342711668004930180967361344805863956375,5709589710994560870799236688023364626264039321,45096623474319059653404578598531497047429175959840112034367961613080263690723006494393289235551329133830892265370,18222365515335460249887907266010165559080686952948489985614763052398858254171015568817828906314827117635934563394965507673773448670565533605935645117407595487274789744711037241129171001263,3446532382046304619606878531121744015262241889292084558416894774567741757323687135937538598289534036456830025012111134126004605865171672622068129446238523334591,2613538739745424584005638087542856827477952,37731428802841881477078764803921407512037412781277224208622464599629929118660811402834767585353574558563440271297,45096623474320426751938651753871723185520714451783993756741547312328983743675716552380723105575224303720593465282,660061319266164889204754722540372255682924030696871478012567396732405049523208916251829065854177533306748731396300754,469324634882575586204132125345887830915820858780135582415932267441502728893785929773124322158183412220414349472582553374922875580390402382027076192092397567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 430928849962690636398208169004320851326476262731509433334937774234158849938868917382157931254871316797657187757435481817663405534628654909225287836539462773712158278188368490876943915024660196365537801011126215218946008104432197515097043301291559954608262997923927753614997301922300241899162108952373984872880766788660271594806583438996595743146468032201667362660923122146307720523142108328455695849512955241360388264702059301880303446226499551104326942331660026729719898747617244931802248740857554680361486869771228963928319690584673723651844847130655183105003109249369409211382533750127736070242293340298238609813928375651500300268807475797798461828958612777531638880021125698930135814766429197619657737519006123592955743120961606141931125610329877577420961406972089515385990479027193210561425749319741411078231169944661819283517464816315240179205423456453000840729000133949369257110864108377215053248030946259360942812421782639273740024368609057099015271389534279883102786853166346203079050786122944098334462706280393114309348204845390332571673667149264663001654930762729840912032173340062971877083386662427591355392775487350868812121411506234582085515263888554464859950655426428112634100107408576348969053641916260613412196182459413230910515618034251775180352373232237210656535207891540443697441515906887506939377386297178856803532241697884606719163276273355116211415608475767496328737907922711842707786349538754857773826133138246373077956711479376324214617505041181838316496710315877127625042342272371132689502460861555175415081570075733527393808098685887955486937589864053271508475344963089657002172937710029108423009647512302220432516445070161097806226037854840380623125119902772715806360618719510997726474276632037393015178465480549622206758204685580288307001367042715731887237388344706060002396172902947381633993441205995799590488127718896445900310794572600216905659052210905267090139732868739675158088307355165536472486072536849486881550400081538855457781040661043315025393418258424901624208974166673353358223289181740733014058961465090937554621638457375263022880321149389183021612264499204055863080800793285739934114215409667335124399414091816922320731849467817710231223678176316058577673518031390077850090203984585650067942192454242607746533500513454158101351621262740294454238222164348818890667677005374866131752362264526005647415133518668124861786310867179657298378149107590818726140173615949472964279924715718548373493931582638244047707181296645841244524866481332384158024105222209947427047525720062766250710183057148268958238612242390266328838330756831352068230841606669969161178891201521413707580783035408262101332810634445033815044216992284034922386485593740546855753664715465175498561769745700830029802239910848378343832221369989863682022541702732367715580686733359078342731606562514776214317030528866974051718039283475783626933490512127497937026714278582270144319850854893889677281700140703206622729102597942336695107526233846421527177536252549940)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2700703529128402341945454191438290191130678,2700699541444414987197835480017109350096963,3744002018295936014254687240652287261963292718892486360204928892258342299308528360072718433090638010859588532400277966234090727824865766417480337707527996359407676520767585,2601843856766451881405263102394783663954224208142894236629977163473012,45096623474319059653404578598531497047429175959840112034367961613080263690723006494452717610991945074801098465411,181237399315404638158211202750792429971251141124229,309095714409466136639781572425548131953044942266913086492994075851893034303348047787109928044651867860639814309650601,37731410423494065674480227464051486272931131760964100768635593253656263802224118148807212846543595815710805729454,2786595441529701806182591654997828965258719907455290391334218463867706213346156816,2700680932252473998375614826718265425273121,2867110390886896412960036873526082259210657359063429837322346195045912920566775245770954623201434680266193969948967247229238514917743,55789977584717681451470284373837296793999506508850297314019006207579989402980779486490219064289607277558524298093727058174885939015566927028516977533312963186893186,484804196275843040406512020,2700731442916313825178785171386556078367131,2700667639972516149216885788647662621827494,93418447403906100664699640552892477067971520958625106882422026030304261824832037852905563962471662786328008324820257909598995160075809694148,203100524687337304310335778969656812013807002697512065347418628321666656084563817444412627033304595920534908017386862952237343177,181236953251495354411147986092145852196935932781007,201669293707496712374186048878806853752439364408263564980853842010327537161990959581892067070599827523846065846004253927950309092257209694943868794619930206435227551059098168676965175216940168580188105297239179122641089878707773951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10894462099258390953648366738170791688606908592730452230516711052030911910549353470589205158719172593561416260388334097555649350776937901495250965386405722290268196749671842838331939289121662549898560361708846971980507158886119097408655139951443250544409453625312279855337256991936697882916989567163259590092348523295041355319664200410434090479253489474256114443622676914263802256225449018720005960576751418981709516753968679964511201547731784399291691668447541383319658002291244481570498555348735016456290390061074358367147347497942627187822528335784590568767592839148541452428693971782968096403416523580666328733293230402580413594504674634432937139134047392386406898297207808729299285859737405339969877348308780839457919769464759460364376436629750368673197872666739711075845682223496711812108804790085728812125573480788111740627848281579659341371598252167223946149941331966731628244638524704813152383354559662267817545052508080616863643237889478852075396964844269413423989454751013385118799298165405417404879716209469052839629674918948522652271358250667726369606242852787844750685158393430812684706291095291991073158886996865035477709847033757602415137519614760897797575073764651059696193937481894990603087647468678364985925034382881990139302960511615915476325890147198217711570809802888251367188830821706830607290746984606809243437101352027764586958159467833100072625773682808821862347087745544922677432278215236633534236242772614785188427409726632799363905687212171299172637621871960732471752855260986848924622540283136027876708112677427933586522881828588058862302259955087211929129326152231717588619640074461059145043247578530939090302500275909225628609263134667071997148434996088604500672096731953856983002052317309534050875093929417591774244004234110255753764226776060103207909786281315796785131366790460674104133235140270726396054987669979791010663832577277933182066757566205866280028264072672737757503179152384089442871984633364860149103282236698734660938761284699141857017532690256981813414808315725566133378410337437535343845793983611485505462407821399263367429457248318035820197119530958392334108538524242476075742053922491152384231610700897041032743921870766756111362871545069558731744911418048515184051904553203746341075604238440378426953654559159932956992822511269744534599758135407868886887468161780571580578907013823325126353044181992238475320286152297670399098778346429769781475511754230043492167040029842689248254836734843049313172278452934746400020775305065258116225333110186944354000840832321649817745211016364983985326519523857251306257548536360565280037428984037819103741471619049213468069463778775836857152503988231711500116061134122705023945270558667766398563159230231933641812034828934244891270127536280127223991055414456178087443047914806232345479450241431338946193802559876327949761981466448513205632)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2700641054682166295609862784042866656256527,249905005630645305594903428385948312085,751327671079381300143742187551607743700505094623699478,1512190372506740371228562380409186289501722358549706707505521893772546625089777906012885438053483180206107331087592669442259164611461491019850274,12776008300748285719172212175508065496342262917172655366802,346273872976620222534336653701642527396,1547501512941655631819786535140562089823844020479402821,199398154735197429860928601628237472617,12387863531575217121104383020312054083598109561239197347885235353784701952735460606057557508534134212248431256273549022855697927289488537916054545260,866556518495984235057145688410978466418532524029559596432319944377561475519106797035898718510415733747235489209503962024749690470994566898255242510660117427,11403619067859631428796342840929257454586367304519666367483153855678609830530922736671392480068216310031721380553414830942791071900476381,2700641054682166295609862784042866657305584,310328530225409366498426916144500615982240741550963580993530636845195433699768561526929889613317598591898047010579442,1131563253100779101972438488135180924196025007068819855320730589937378147779364908997134812795149410190907135541191566115892713075514918105143756004428070872650320219595693758850578827195451548671]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 466039962253365100102335224516417506942627911590870371266396755888667287495633927366768045906439409492198237961849963191650749347953546057386224308739899323872152182939656752928602231719568909001858728049976298077957625920819682840375690794925385253107773359706795807915806105686071721164612042939654611998979811719296043296027622507677574491545450353863106401675636650315001282251706940571228881986028139150502610137654452656226864125916842931833697471829751512722039991036259210829626675728037036105008184024118529834950142277477262554357953181080190059573643992300795751669885850381505202348752840226126673422431088976032859676185280822309587938585673447817883353963658461324335467500221889812942467264991178419644199886729186037436355638303662368686564480777438112557326216826397920007860811590524534661197278229578174618187178937364193834684722342714238455614229567527069004335364228278663074331634291416790939201834785010536619456198303978487237035272080881230481552785304594709313807020266310234311078287559914676334677818683386671662858630616669150241432241381144801927094366115155482533107290072001756037299805371148887568693754394922546198274801086010242916655286774697631860836607833815981229051160581290714186927592891119112407707732271415127794746939662100865329837845530833119362426992251011156772614150727411745986476878559714120514738264478749017331916984651761469523585529531788931992170219449379801170180377070852845675517677782096552395669810544082946963138207509244823117164795180072860934199239894416261679505824772299364693930741052676743983914689131171140383603560270935143630486074300402986880955376123304355268771413237538670812185442498529790373948355960139911545970992115807561145867589980636790061206899937344606792097721299161168672875823058959574753236763720922323604045126646015949815090654404534828277404889136631079864700706276163492036041543072261396106496219835201437434256209869973660386434727185417981019159264189396635316558281252875938546243946246349994099321279200279080947947855428606466248979892705856524727833654228427814939661262575836409016855633565789602469518335771283271747218672995652081373229039437463366605444648844952174177207690604823429438562006344935198757272438547548628948915072750742507345941091935933055677598611617325312624283848871582334931950925756628177430995524686748103343124167865525770453301947489834580087585149071108166615918295772641938856399547779080239796530951341556577608945226984501858333772225183731415484001424668049362627058462251516063649138521056268382829759898665077252302807976966929596071883500683209429691106894447648420144430979290635034764789021040860074046742598876189848128200326885176505166016917884890653218720187804232692395298923283136347871830549335860555392039278272755104237740109659790013865157216716)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [27098517496472559311170319352800299,2700682261480469783291487730525325705618481,2700651024622568841392742291916763598103801,11770763109538004475428670007440092314862506571931815781677,137752015900705914540324442615327036250810906650043,1392043343244583914647991069449372247874312415102498335874408429648267801578481779378832045234251241118578044178408350123714016290271,2613623144668471608637579713733246749189601,45096623474319059653404578598531497047429175959840112034367961613080263690723006494482428172082368153988353861097,855685296668601942460094853574737825232595357393460261681352644417871737519939785884380332151861397267951,37731410450374284257785836477728043451299431429066538878539315899889152571399434204171101833010965897490630977008,193510998768825270724786672615365057812279011380650119459457133628205657670046150991953159686863813554824566294987738555953161475626781666847060772734396757728472314214186129401339,2700735430600301179926403882807736919401980,258615013856562986997886655152189623909268514627301656540552763801145044068980531592990631315336102945055532381361335693314467327]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 141626572084086527869369656889635923184007056146334868414147725117979918428020879499599452508997363382314393827674780736060240531321150310552460570830555789908984491745106365030825590209960256638619963482749229524915848535698267095830196244569173207730256405533916890727674226313867317077847857770236551953386494899317555013830102582734254950309759050605411326956346747640866386288769834392726937894525792436688670526784810845269525197673578706019525831335856106407377055827278208188580736008616071673087182961757580513009985948817208630198529303341049032437976199549042395976972499120292230121543275442013795131182332295344517734252811944494512171402976912891591836148209527529195356271394556949329397664648969053343921277606400301883447683926930325740586039086727117225007870860066863214277792036417371232077352834311847136411653481168786155643457757034517024595520883491124857905402983550543978138320535650391007442122811108599505301235004043760018418777016923659079873819957040504972132532393371743635499716149500581457449854106682804463313145447924107253771441799123612268522857567067537375284387125947015166780190578711722413159704319372492953037701183346657614565819385889220896934635839831151620426235466993392249024405333160856544266578367259975918618467104094551448110025736535938703944621261605482736243020773994809635463235975690996843423075649878028752010790366120398519579528280200323902255691184065337826613864952067128760536299106369684444115248642869131999425318595088065238244551325585357402296921511180826838204565870031025014749820872268629718278255964160198254503318247541284823769565578799721985102520707312923265152125694532055441783472711616795375672860891388066912913675283778337481472036498784990468163280426247069610680501984305081497274911576920817725971680256358987242907101124631303210582944597927615033773218183594860355880883362608422173295912548407674637800404389983750365826087013724957232852454839465364145773176526723356031739265072419854247765799631215870437314615980412450826372389841294368457761481180767475815978568493436987271946668892913017950579162739124932162949646136643579807586176879747529830857135481922930605094829211536217801127464358691800583984582561708082521571167565204905035389336536495328998644603879648795273475824559798565584792561791184694482597912032151056554252825533635246940086339583988418758081385306038779909741026605976989735069810856516719197494975760157599104890581667225633028637690427713090485420910663310230794290644274161848250356687416773103763662221457574517250744212223478652601281415987880806081542959521181207624847728142873398716278151793102853212691350703251729476120840679392001972121725834977723499361331228431192021001846400290432782227893508081821669777837431557988103416675039710999060638426583530068506625684873087385342442819416430250044)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [900985438742169208795271192782920624634443411546515185,30992779767755925229732102632580879,751328401830199965595201289394025873053751355124295576,319035490404372014933574755810274191257,149555026402185488368925382456721811354,30506011843208074879754457489090460,254147413400705117522357771618394954485649312996254496846286636337484705537826429180848029,691534196802223785750485740800186499409824,37045439875956804003746,4605885061461677926551140176226121816071020800370516787974959661850408522524379949696842004385976587946928035,2384825119376860448317884896470233821947812,751327671079381300143742187551609514912241527158024101,59180199740703496054694,1197407569992621795658484658882890735245172730359195560,96426042353473640226272527959391495109624083894238692582107049,4605885062828776460624295516452259907609512744252239161560658910570461475234437877702336587665205507441928106,4605885061461677926551140176226121816071020800370516787974959661850408522524379949696843922847360253471860651,253898206473026326987016376494206003116,20743062246510146776556835613390389798198825345970665452993041718725380324996736338419199663911033289411336841857555329296317,26612502229795121375705987180406733,10947748436652595574647691732981644784485958202513963118418808022452418262400505885484905993971677,55790046249456907061662589235407700539909415445755262849772439744025716846591606833553386725350944269718768326160919848712354117160922121964869689566073633118463999]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2121009284530855849587103185151889185616681547967405916182140423078139478019530779530828481955808248995985703458088689048245929324941490787419152277653653271034757044063972408521185978864018056480502099069020825241552266592432324653926154895960875673746304497094418301988197544044679559506991609630828618311315932951596306689554403013786141362057018263448235547585638944256677826936487251142316895947734291859694833863426783096150767884169014016977475095666835405757917956618592940627315462646570644109877927871494706453813957010566260459887133188565817259467171841721600858933723022608613907359676084604465611907530925122457473842162519858299729109645099059411229002913354161369394153028770670333544017217188688963875703006757014379365392884484874393871648059790636821271301648040704101447951835225343214766162285066990307550575486846254229538923321254633138227265884606095157497183650875807765010521523195602473635130147944588731908026126113632910201958252141274847424775838854947473254286337809600231411254561483759266921124055759226759668644221749276135397059259171312107272197297488730768945875444812396415345185819508428383742290566256713941694236687706402830518418163642616645213650519831776219717928642763867038411808797054672164652955545833030297213255488391986260238227205776812122313372380218380580333506613872619111106407764562323891841558496794678943395855532976940809570098983886038435701608577819951270020328661469088355693381346569188602252885771550299373554568474437111083846777753840837136064882077790692727550628791166520466654650631292220319239392948027926317833454224140422759925096133535471921994849338737123373526591689987867391418115410076758966175830127064307669111870994183690379651001244032322648000947331449748024112855295927763937819638609771840300921893848299300283830904127602872777116855704134511485182894843416439569499871935469786748895773444517345687163423940031474727936456808275666687816779933553291095007469181678884311895538804019666202550152919188952264565025195549515413799174651382876349046082023279638654532848605056323435882445313201413991746633711565995808686607948889515012728941595599958206072466194546271377323360854337675747387861004732402512439548647960785519745807974081841711942947222685185720359283083338666642180859570062105305688740103660148386701916340299317179727578810660999307538404168224445546093209816593850446805849141854151214795068597640739824746186173438848481066622345989414262626118605007500872111319368008403765491884608211618409325604151142652895199849055585552223802167546584133276839163284757611318478852959795109022710558643258499743178431346407113065427692487262704047241447646822455003376795132627674994320042372657268731461189720368752354548090419977124284456505543049447055583205821860420090699638348307265458997789336331743077718302571918094357610851463053642741235357330400010367009889)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [70000401249179617265693874106754539970348765617776224625999900251369445648534928671610076895583414294,21410027668951028367857231748961115784925882482,2786601774572190061124325465600570420227435641536178755564952506533137298361526399,1128539420231766321336581520519413645988427794913274063,2613619156984484253889961002312065908156665,254543321754621760617077277599697644092880471879313450888220442246234165022337779965242942686151318508841816568697228285878741299,8624598585805726412619373088678387166066938723907524282597281488710877949215033341272080119156576669112215896,566724052806774529516882056977467413962679422311854559046682532992282684463148963902199403405393139345783,1484780446785067220994414828219895286420228250608347572,169927165923411122393553597344894073226844777234191691390918997759798315475244708675747864238914930778197475845205183536839109082,39665940687621533144505893329503536141054443051202749671327235560281814435843434976891027359071990430642236231981909877991915,17270416825343660266440944386393991060367919518908386495589077890946309472278384895944548626305415547784918814873429781970070771551283362545329473535016747224786926424549184694656482945535]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 240017917298420281314514424571443699643237553615298768196527106781078574467329150664150211864149045581949514638114018909366300092857265931749802495583874618838912990936913298678870496757944336568577597202027661520576278728601937727216513949416746091545769358064855569307405053063179355696467036634077765206292989327133409856098535830071057664019060172172192869824696818899331093126997298330032053805793141297478930282163504779432068504905467421994524540755395451912535544636801909980844811611383925985469149282593263414612191250520954861428449476621403319631418271729268571127310994163982145912228723806266928225775043559951082473350188576113966852867274253194348560286189130478390989643498292258485393942732719213530609311862727217114899440299536965909297120008532479147585506698702740456073577241552508581526691034877204614316157697678236042922554995244484699103229572806981828081374094450823742022558874326633505829155249627297929395733901313878871700063927284407906316364125862118585011172372492045608191729274522648703860783356601192514290034545829748015451468088514137376493569872272272841239886471723369777779052309417793803899499316257609651697529518770308869996955802157912868239627505072406906612354628465444042092687509955581699374186328285719241885801073117823997451563451720040972798945118759628628913030439265832525627144301625319369300130363644856390714400742957560488696869733469052612631827970959429696773051796565718029137050215701647435566217315978571476484698272740594505434438648539902604949195482592831677632111212308106163960050225064312819535505601018367207328677785641347059059645005996183501498837094563433531183987595261423793191055106092281598192101080699489740321292555751320975098633915220141377501374163575578164826766737400288256512021710934259625856732244089337413930400269134139093440043883242693671279078303424476469965636760078552337542089471169887646904925502777610518496222969480475172514452170219334084774291785073901046250320050563481928081858417959796175703830278472446435611583862430259403776501174898575601727565570162232966203209811079253083390011663670231018035466167423118283812789238328158633830627194155328374740781326123002396267063230187491625641674981692186454080746451682932122944979689819260962007279872508727697628260228867619067670908110360291173504056527717455334593405108774002682348849781308840781277942425761513062460775183052452245667261228307225996361561139044420965282222070958117886302925335831600079575410886866890040965196717910678006714587142204280849698937152939233104625945366033214332804635770263655339060660584387143127795759108921943906523754992936088644725640881385595958992822972101122885018479300313027797059594043212926719519529580586448746200767279681405489194265755108339464700323394442020604597636916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [751328401830303414092227759957897941909822493971524167,70000401249176134667216986426264707770118985285299485336990771470419811912294241216658537025041345127,150928811606085998838742397900163303628411907743608650030714225927823195162542748238587248253478644333,4605885060914798532433130908885815809598319032246669423613050616086873194021497042429378915957009750755388109,335774127095561961663484786913764014988558512722744738533369863722105633822097751851995706054810939942527663902868946269162187476,40990312095076669117758978206269722354094017429268312303507306762879321574771101028136733555775121517972221150995163214523154,4605887305034409359993474315454428491182698139231501941699607299203763623388301259352367677209253410303912724,2532112090638445651435160597337694067162942547115559747679814662930344275761316845949707392437978547486625240849513032537,41216362200273177273371357299256272,1312283015550848863655619528704559545854949,8438462911337139104350621743033320,20743062246510146776556835613390389798198825345970665452993041718725380307036707646654162457223038470654748196901905502415855,4697647408743957114665212493419551878138218539167059064627401722389910979894736200278660385308642241648536570,344805285628870703035623762044258811008236602905656391619145924473670597703858282958255911906711909612827578039020543]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1031547047455033188701685073315288678132736905522238788128575976085527020572776383691725591855857864177813366417877569821845165419893661823585878724107909843776918830832257418159542235517584825100698174982330165474438108348704301953299998044133550343256462737868419631768901455154924024824290390311164438476863564519723628643592651564898743338690072621820067839706429046047737583410956560731540925472910815845945229242614342761295694077761515872993151878952567610496116006188170330512872436524538181490056589308048045011933608462952349240910546068347536871628563079847820829973532528246806913845819828980524245460945168176171975672013709616388844882113850915129114602807820344759043478416682089577136992160450673825103155377407903454017392362554120189699693393369700285979163426347524153859605818426154369567866712342069347353846560956602765641675043476008558377405406747358171403685938317077493161876729268261072472207088309148652767164701461416456351306416362013772917133951383723949898735353311585131665604091044615171800566545834788310210183621068238135951809947200794408411661070268466728809631858331071080976297727665364413461969788045683316829249454278252085374434101851519254947220420733342310479430486725305926079201223136500524073506555485287231794036519068964399924784196392603219105996172509269865292760001896392003375977201042678917160012609324802627807809276061864984493785019506736698863802660994307044285874652171692346191031164847900372638251382103323398957728280118769702572264764364547726849907101949969406158408354854196020875799304825580841254419702861057863319069646522717945336998028011550057863614278480515962749440134887151125303909927681625123244293780742019176566534088611144862805922472500258925923625859935168713264844168853106802566239777534107043911659795852319923813201983330659475951913502030126815721099296481702967820251412791228421801425724854454621589847496323948790042105756094983445817720605260107513878570877580181071828005653256447302584790567146368842763352772929935534990506365511538817824731694363526502635583993920729948723344324683977023835674653849007165985901014916527036202379184033198315162851911454012269395108102191061163255107057862320971816947436508456901708713689839898609115503089458436781173321828501907046251931039462191031188483811349012830455681562657100788394445249081338467778825143852947675877810658160569287448294345869989511321197055290040377857692701757639290273153090868247264057395851205368358866121553032224578676286881042331465253937552516110967149813343448075135133395576150261030497871155368521599847572638890050448151459241356091543617598077853488221670993881795231148203634106973330494101252599010256972860077498082626100489091477313038322953045900290324148938724283436990399246872746165472853738889419062166406180313617681561)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [125838018406980163846269151596515177739731626090538783752155790556290998598227008537767060,41378641286560870842080990091750557,96422462398992846541990006259723374148868655007155658126470324,38944752108731390896214008426147000,281815159430835933474880638420690152634,22123651519957929005267088146536311128763870424,150928811614239116947793714848951129474475791198095553566066115393715602174560396604984003540489350361,2052667653387256216754688273913291515964636,11770332089685969477380035096543505801574752521879648578784,249910522485676416695203154688720547076,41216362196644038270971673260502329,99641929076151468717825818643073461408021306004813782291524938,41216362196644038270971673260502347,37731410423494065574335464795495481299801804827360857243293233033353709686810065645079356685195522363779769806169,1111044635608524332455603752583063986516543328604012062081787459992897301764747594132379397009469105253722,70000534789114557636826403106256762913631384829934057905378801803547835548260798240032228840131013979,291120890879548459426253355237125074268,2052716168505033313294209350565311702740322,181602774724732711589776882802620696385841525697903,562241828791708739226350100867246788135467705527807209551166627466578179255704205770570938377767100099978,766335836255271964897766767335262818251492733767560590,11285489353472046257530441827488306965240622480,4842033775193935196131883445289197280422533964606523815324353713937675070171059945085030344023166580010749924514206330259,5909997299839879846613365721810971086833696123495664594331,1392043343244583934349745701273099480646757098965277885553111984765836904954123859701236885694613903675307036348096553736000833170914,16054300278772195741836878868071212636452568536804615444635874886095680192199926260464066323033577,169927165923411123896712590264786941936576792015179479626545516543774708890329175652641961984553220288434036762883426961208749552,9990363697236926937092600897781206222440359888665396354168834158355907017401858937514324882662142319931303420632770483265795243403261902382465920511]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2860658859731180888601223079191901018115007025051881368457531709138109486247101856737425570838079570076883696922407566427880990782273094100771336543464707592354827586173820656509127729109411306569083134884459526299998041696131139911067668745489334151271362910025651671974795585160355075385031490539528062527130351923265137421224919813933216906549632280667493886376429758439639202208784070805561534965346954731375775686084786338620104517745910197324917514370273876674979700433572396340976525589685038644486486583293676111673793077957810602484025088344959132135721412487682446908878433978738084530628793451811010059038889874763548302464949501312492106171085666422527691636820146660890044229157775561653272179704768614143025455069059601413358110810798366674009188466043373949405424212020339837044783475106368785849523769654224395278269752742905448376611696579153145660011822658930874180737696090379618003115672382481448748150287351304682326471925073429046341034178111184121353344568758760615867743291190373576378668740317518848366132523073562792191311294677936310495897237849359371211889006605558120945089632972534570733452401575841672197035114452267531713100434916139179164356838671961435080023339604049914369619909649044163016170989267939391601208406279455505557731366681317633864823588008148887170281688988707484910092436346747059124252426536374466998666901479467664722733498636467019891698977143442061816666712284486380567499782411492253464154169091978144857041818534819430307635314029720434866759065050725197360519297907322441186431362444460462275506464284581495941088865915272471046040362866064146775128406782043037938939523770002285076546344416388381440220143090905977467604526632103891870114780569840835612277024551338943424752041070986627541625891623578604044630990501301384369066356674944720493547584939073918564118456121398821438809565351190785731535117319993658107890922413287769376961941122532646911923483193719854671616040364899826340049645610991293412040119692131805500703657157124682570335111911110197074768879533089073392493672933028308598639341604531127943983103326103234503383352789662042865479146657994395631674390698457558951853702373487433246304894920704058593228119325750675438543301651507513447417833905778777262921799735229324540333688679964787951471461369989027793345772172440948867260277660582311895538450806954532156318591027842367077644033369700914227810986273985283288215151600780031061970046443459078880415178083017405330130399728711478307268863715781471441548400972933159240054033034199055567649759531713648137118453508221427871854331078716411518316050165953695820342588902489824259882580142940060790702538856138856581952582436039289691037884293542171450328031761848463453160970120098786516734017571496424083867640416746850351127814758476540969778522740543570955729532700730178055569741327933572671452622082730079905033782657507918132505495742)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2024938603241262605277455943875126290851504451456964748080367878937197852745480428444199693905,287035379367736262650197774386667578599634865202288840383462091605101190444096769112799341190839956125989114152188157812980330122,383605469997324786332954018133167726771658414648142395363762582285421468200594,47691932754542383055376196788303780622510921660638514848978104715261014909130233025680821725587925188161515882934065478677441669708365455889416342675765395183480477,513830518704249067540426399,19392231949819658418051854184328867,20743062246510146776556835613390389798198825345970666336416574107917545116645486709878457577652981727220815902660655975608062,696981374021574484518262312636021608328962,175756991248212582394792564435435653304616616636169,310328530207045698263452093067277517604705668665559780231940579196674074481574588255007804653055381543151693376007967,21073691117280864831160730979859490051225743029802750663087711978170098827837298254860017976400336124550430531499408707039100,21073691117280864776112284433140258712172712298826971250240033855551991510879396641911972969568566670288435935645599588167586,2024938603241210715042840774388519326357199114635296034915866544024005159673935678541864120261,169927165923411122393553597344894073226844777234191698627924575092060529448431272084385139678945172754138951613616842627780554741,5003424392724857208329885605469923473167276671516877544561257870981073661126952958203057103866771318011870421380154011647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 139708874421005116739621367108375520369095041255124394535483582569510559656114203389650246394024175970148791620650417945936571361021634056050906948980460244357907513964586736763529126089014316631679393775113574543921683529015706899510920440952705005973027857641930327554866542070546965845518394159299517239336777923190143818732156604211790006997025402719690785179640853854600930059739717701718905828199980623105207519797238454679352302519453423670313887022320650804806822177717598375423323675989853867802994391470196603902937815740649972149681214821893215638021316434889516918417511902266598809774324580062312309427772816815862053348434053633193013720382870526386838677418973426270203841701907889076057739800940880816281800900586444023393307379546188968409635165797002648566949750624375332257182508555754587800794285895905256909448880122304095619583640243879137274619627997774007353775581464175629748356354572306458888941062552425812222467615473755300910335701858304670020681926696537168100279168271620297590736766587028476680895021726295729723484119697201371992752365168774350001751112490155794705174552384497931025311631862089172683629636654826549359895191212128077798714435157855662825771050046347080596956684372969519915671738363154584486348794902305753394925660768065043932022237327884453861586331035793652353291376093276250608724724547969094324080663977617735778172940493112598821836931288913868190000129319524763152653243287031981887637105405332058484571402807305568011290561923403161438000205626706126652267412311758251197806978520010159084616964769810864094127985690835158384446337602666575604047358264003225649177662383482573782672500149285476694803022073469730289991494798557594718477690553712167766892649070799380397349000910966130711371595414750537160534044537178420279126014540441396520928420366938165404593559520302260900160603511670485003875283755085899678926686767571907356769436074965980499760665123322414511374696582890021330924619985292890239605433847368202436424840397075339243798002223808775365105709917739830274053334339940462954256088966589696518991055992082336772043506485690755001800236202855740024360013840286150018216380164407039555703687392057468795464407161893298082336335035898264094765311428530599057838254796137143242335919716637514865718537366507168161174131643315798167704656697100056253831896370064102955856876792719722665069972668911865339417074775806714950514570236332440695530870327714334486188704494192381321599671768207532456169954120696220255389905576932797086104749493855340464095067107979840698851901125555668842042415003007532935498294034014384072902283124471326482103699919707309762586399463302521609926114522177719254771659262279892398832253869967202581932609359765868808897110902096969705279105465232359239691325738066842094198283888675521961)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [12163321473407991179527594510691247864283483159088392581237,364893450779142356662701667380802695378,751355074413601564994288739060256692339635718759493866,2249014550538152438979482484647350650077737726385682709368343147035071232145268620911352230124,109644487550604085030431446737950130964722540290235284735412368954491005969814523802302711433141956849,17039816598677598701711476423398615279512629680,2532112090638445651435160597337694067162942547115559855519601331532903454429377194028230086986556237648915165263954031071,1312283015550938009848067245114679184011745,3792988604154427994387776228763271146174077403366638342409118121740440695717810841730232892266240938385450568157458084351]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7807099545718366075633638571623363124076462458493390710237874385905554751548343225576405429842527386439074437108888136940079392108221137259406794107905490342236889263614321538746916311670797607782905337236186813602831644875203044853601954047414422054616688345548661354775711597089432934723106355751053789211493646030123697584687707378837933703002670572064589862619819835732353829416992265412997305343010806325307777820679846549973761750623593478120942587398585666669919007754005447292999040692504571513391028890985970565120438303210980225648291243819137542319500525639682591176323083944396534789544193844799188818334261365443353205516673991095599094982116201490836453415742476503663494509566514292299847791074026476200618556776804887731587737555276707951553718921859676072816265113638332575549881521026289988230610722531823682971567828357191211702256270879184116564159799027899150370767884453527097626093023419641859898899031010424369592348313795262846743535080880851839281734031168182400278684021826436663766157761052555165248084861482547423326383241945942564085098804183923960963777439615141449882397875073492294381976229757121012561198817924881291325550708947259461251940780031116096092320553638769037408345482751564503594060519253933425347028698096772350123102805573869154826657003987677288635043220707974564891957520160400220439950034773093892364547559325462557791692064158680694755726084752645631322678229859559423206865494071178375060020908876966254851855733334465038639489491370086007396586622768317971425999731510477922136236017760836858262162690151242049035515810184487688456608379088903542306717551216491137958362085941142573384223430114964082834912419608034158857091302014312956918177090449000786652177291928384406502088862210009157615013465123867411673320458736880387399173329712376129077449614718580918185655943915012320658836819420973002306779646107410344672639976669100863883409372839257200462350075677966622349466698688405863481424273083965272408155835607054625925126338697585905513720145805777864434720027633272994615602260115128459830172615908569788430265080343249505862534376819764800853915666692737565797030505909830950224005919486724776757414698960431542870114200028207121247921074051113706928986837517237995581258222891163646689849627247731740187716884514602773462113549222885334307583882044551993700417995291025447181132564057610206653279025547952609500925000230558175407943510058262116429450104740519622713617686353943245330280532204562394884217651040316895744860048920937058207599812439987360679042502209460755102488827627292201887236606460461255775785079648699804041895485785149996456086768279871631623159157341096672794543894590854921889262079656417199159303443697326084903840769811636982845825952481662026852179561034165004309435295211076)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [83086567492511345271116615760311267884,309095714189263385184956127604698982807976385145942342137061794807693592367500704994542368548290773731903524602753616,80356661767205337177484018213261928482985783280803992182469202,1113221769898130238389229298052510604368631300843012532792490447450707119226340357688159167980908663288415,16226957768730665866535124361917026,5144639951469642919256505891736291982536770538024707167939346308787507326267304731404402909105410657219960406616004112998,1312283015550848863655620069136514831299175,6686764528053851854386779404398901071736965487751873956749606822294188,329669314667782341148637546343317385903,6277862086737366986296705187552357208733712545108251587255,24502408643805864739756103581512376,319035409433195969984249504415658029753,35374939030194263183094724486673091,502413310414448622618803332503638792490838911480523294246445809179024823618971362797932272368851943750588320514060996,10740997938148754691748276471768332012935005065089398354644,40323866849441164827051397409092313,11988672989496971456849742888571444856468741101180894463662133151616442539011467221325315915941409499574870324643187565724752589709811090395658040055,30114925302646049254640923901194218726403172774595447911114755832424338285859490411265,720816173827901250463520160385165748703319391294564555413905486594,2532112090638445651435160597337694067162942547113240585654475258604826509399024289391265211915971690540084199888477336366,4605885062828776460622802818168089025922762637638498749292555637822549706402878496490557801318530490829386543,4040908328268771496990140019507,20743062246510146776556835613457159765420592305506590467594895166757303593304012360900938580203486217222000970637128067298229,270789598507603106394217023046406888445749858437392499787648934853914449770354440443382153896434912435575115572799559923011171256,9101166992556668330353607599675213413031985864344447705351634059297976688044311415165214164249359699889632201,102809262049737279564297086816421576747038300348030717157227687982245222397549951942211436356548637656,831361022654910929268372233851353846853411446452792960562753551599458150472948763142512280213283177221031800219903058063133709708121656282414635078289306620,19148843030952898521523032299025407]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 113183016381858863261687622188590185788772140591256225130582780463867825046450914244151256683613995756989811446840124368656982391089641762284174094397946852926829942682282850993263779095881019057095978327398313473370712658947951197742105281704618124933765796451681240799673853633005612046071663281168392681102827969639744597323188922496033578397267987775694121850990435808271920538905183241151305587672055018061017936356603600633271386026971374634702116325017622559740682766506488635743809102809847123941055191644747097914603696852203209056313752412666551680531620044509370050187178754557530024811524904563331939055238617221758204360888284820111811604627808071014358843930030477873984161254839824769933185284907022333212925878736274418902876341758028030119154512139329603627001950649081164102830807521225007918255025370064741571209153856899804485035285419845688823822532478411855127109188590844182727477972836335465302454256971522198382455746345957576490090105421325222370171098468323349422250534797305096680182937230316375565324789314722599871015216226573681366525826949637706860066311840117512158164817357476146020842509306416088770075723447803202552337095736895465761879003973360299876605036505725840535602622576358075781473880337124925059592613044174952406521167228078611441228911855259360875314391192294842847248755316604098618151889955697834909350210937048909058522562059517747628280161457445914824789994391607565359301342002615435663765585896530097916068199868078894446324622354368254287389414254010197673689874108196297397761283443211849795982493675482941733405447301818377062407547035892555414177291921845054997784293215844655615044879667664684242455377928792684086822985091773964240814922200369111248354298031160618645377500617761912898861846391059627456462423722655374411289662110202894127835996581931730131894198112973221435961839286421246923994923992341499894231958685586636959665035075587455699195880738385866957088752770763252785109379401288285740416108863700824970856300194848398987305289172365500752327069182085278138079410560580253915689589861607930672988591404839591401097108541182948526284806539618684585762927432765241949647728820653044341329059925591885130329758427020259877438227741439899729524587154047211639071301092552163580287623584516981881318064593361195143625007277124524033826891642425500339307048542346898463635516569763969802973361502048021919882534019241969003003573576029743194465258368654807194897883939803772258205513677648506252943423260518967026894777646400999882242865546758751800117657545864184757369519545304937117449423834432311182550884504611019977867845835601685932429123824617228107081333141291462415098775886709867019635293174280617685922748326181302329661321014149629631828080883494678011487873301138361004697358323135621641796681317236473381833394397567010046906226948207391385864423275251194351333836671979675939603562605678431548446737668)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [309095714189263385184956127604698982807976385145659251178524811841407293624302720971015643652703038285792893254874171,324943386143256339527016230951177527728327375747716156278788566119781386998572480891425242270678259691103713211749457338942633202,314022468287957680689603253076666042196267624380696280346993963741619313543639967438390540385789101122432308504704244,329669314667782341738987463671104943511,184601410602286923722815156084466946172463305706292332099372980408388195748339341569827826607168243517747514941560583579898070492519369651644,2532112090638445651433246352435567347319956698422865704667344680980835639835264875917222878901764881544207076374826038762,276204638375062052800095141528293610011178809322797358975216769129198155246162114651074807819516006911572935478730075546979513855]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 18261381215148250766726664515581402214966494033091404205531170281800334235873020962828959757210754621546279145827593635307111435757673852016085395928504212991820805934692923444530111427799706822325336015782412687058884692063295090345646916792568436422740078898766668650608783741226700266104251410222031680592661119808966785200944141527191066441560069059750785706958418207483855539667679928923696905181855376016408111751655012599294094066366665088417278839632432010595574032334930066227368656024169780046570969336565292714383055378091032107295257134108056616446118663482119750800807194292983588870657479794439788990693987335529955482751046254120615160973075725508094272473923069725193820456829997979139363604810436829394315264624762764086849798281852455287507769418493091713622954587648434963669221906191179956584126078536377150402390318844096219400717417236882311689659164281439387549000913266527184373764385949115213164563440653481701739664192377634160589196154319434268051671892735177082335203804242881731711701471163695451116135583076084233874672451476002329758730725558383548552578378311110361337624647517909388398035890658325345106931354356538037836638823581475142927377709011812433692197967263583036791278123586776105470256945264701334088466895272000223708462692191204131621822636395174928796276623890417204889171289384530082451583375792929152235834544458342769838387062523948980093855073281844500775138043723559278360098301453406126556094550672486342324656499242394697018769545282891225804220818668019377479871881606463406591079728672498630856448652814488245608310792636862362398044525197728352374850504465135158127139401634904771475697136582228017029903410960523995210742072226964097706497286230275207620497239654183904822859253172840831517900700860036708849751525288767019697645867960387522323038089687843358676722348561030350853355921561461154274475950396752779394692260924190119380676168542451628453359635145742554662081273441280122387872120923149518672928450017933694362160697459960700502722666001494871618647632343858470589915422710895888628096228489204228556027827760980694130585170988940154962371145090582980082126084665988764300556538805639895710126796532315531940392629206474875218676550799819210542636360760622285102951669394879316141424565437500907636665010944898396245441588830986694647249838570007619967047692525862339570520118440850706094024907075655052963457372968652871873291351604187238903012261774240969828954046497381791253075928490431345594069692562104334957113846715781009133335382731447883129961825585546228972470329651308144273406627540116387458584131689119968360291339079880600852180388762132614725681614743288784151856060792888312147185062628353426432240268749665708282362899406069107436634375904379557224018785078673109576755761137)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [10750260579672056728750095221348734797325022795,1432929087064596832416953728293516355616849464574053881316592920083170714569429300369074675955832173366921638587826659669607955904143528120825429,135891329333267851365850473203838861434848286020852395840609791886960601500320010679923889350755497560,329669233399487385192874699813278987869,3733778287938067680007212086883,319035490404372013900286766138627438180,909445189559342522506466070102552704854725485547567023722456743477661224551035762741657922328424310388327,1959753451998507157567931709093626298881211338694354399830466458976150339221531077081561577064,562241828791708731268449728543227760750857031295229127034459249017507187845845825228589109262755611915881,28485105911572998076010,38944732301689286518546119238104683,18913215334226889645167663849805060888574834286,2183405872921221151420417381524349962696305,2945653665003042101881496248761470667535987,329669071140174287171688991064904447604,239227716308411518257804163707718054062647868493006737722097665234058938206555875901453947,147921208319570934473046667436184790670157188660213053095318522102302346531599725989050595637235037820,205706752453403501239032384862340174566998175649765005967738648192,329669233399483758415199645759977305732,319035490404367179230296297297333466758,40891873363220617767747731477673608,173312846941681962361213450846629593602082103233397080009529162735756192215113429699222876266756355462110976537199744720635967114,33103121026386701940972257842312843,18824324433768419273541641257105036,21156323123231199620557891837970432796135523915565626851319253653287542087106036382793787924791229722153575029034786891511473,4605894024268736005576198922434465945547335071467096681113887105274040278522438770258561988787495314372703922,341189497632245490297385711576612124510505748118335794400016059748060024421437328869691584394431194954236383649235114637843248823,2990996126347006224572701947577,2816238216816139561746950496827802397775292710645338406880712727762920543011059388,40891873370475058327414981573392061,2384860347001764141235620428828700319626949,319035247253147302252349043048648292039,1419776810638553843201102993249328717725527318861675609617713598995053429560401091614513446965908191339247027947106161744675705730764,2466257062254640954353794102992,343615741612568149783125404800753415889,12359528821989312799237985920606737922299001095822270019283,1312283014171645010607305939876146458408731,1292694288724149847145593554847764634991893984819412090527684547389483462630576484482170330751995417739762474688403715942389378014462206737397535,37731410423494065607730632591523046198086703443134328984782582428329561722774648412911365790053514291028510750705,21156323123231199712302315420211584722185768360595264240681897553802557907238423525079261451638633312113018627941648027891704,173312599025509988043180576881625743890370197138110858454167042861511590371184632159651199840795411704730185796003579091969652733,1628422672994732251006337694028046184997424125241210879]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8930269583955415081871591087026159024450950384985514972564457552296566176461681196418506782270606972891584878961587656584410838909020225708949065872982772408264222739717684646620812202357872180898927973456723465531525088455892238159232914880713810967836781606516193080759502797690340531665992154060597659600134955868774132969136680884469936361661244382882588488760017306091693473027202123645771433435284385145666186818507485560253129885537627811796291347600005025508158872603051534138889611393134766920411923901144490279928036083529366203391865695449551548287862833178911703359404012384286791034493017383876006671265692828647289329483992662136759261251696017173118518145549445138542730263549927021138780366789253661917612479087930192726698435178735276477588757058811584723922642262590120079596089363731518354187926119092539250925426738371123073013090074971352560053781203053738615698037429726219595902819499024334486540188427095222950767186477382447998049853827124508294894730851696267764434311465536022544909146214975666538639938192010909696573474581466471673324165800951282776967386519283259680246583245978580913922512705615151316359945338761210951760843127193780443868059656185456387478680201825448149479194479364210781026569068288951141092295910892428991397192677426144815442691312534746169370254449464242132765273374388502786659022260839254521683632659050259197646939851592994163512002585714774489478431644276159799519709274759361625764953842912012418295429820146185078526558603954851069083809728717725414079572525809961799579334999273728498430332678531554725188456162827046228857872106930961159425344281647445665218373328930493890222534388748353401018458531587884856833194616632630863608551623096993366316069842454629204366985126382036575320050958136261042747803587246959146796048898255523708570740643629121640593043194609246380776120904946533643753182571492173149812630661355843346140932150312537435749944113353429406794792449822696695024372857900663998308890719082862022596980673973077876849352760525730376264609047572034709830699345001776568900665371970644760298309566883417546751647357712131387492865759537009251200274398353706184335081397808234799328206666249706068369537824898402911360976632511712844980366772029306983928488848524391476154644578703677993427588062211849939336072278593459075094235378390257840506891668699120507281513044159091718866241194841151088877157526623040159223209199274990761445502967865519708073454475179174798265123808013353043512975539642008613807939221907102470630807734993902060229667997393806840543136455124797838396283975581767891261558386118573262505071063419881958124053376066444898325339441935918108547296128563848117452878129186865501367812465343157593366979441846496261444079886768445984621883471739413582474397832628792462826490090388395118193669827805191903386637899837240899759763922156166594394659868602872212915494106121825063353056153380393700924205328113774133106308402435574987662715462864107732074193873250929152637642218030029210009943433162750838090475769644)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1568460177171815787977549467101376294105667460831459354,562241828791708731268449728543227760750857031295327212735385372411820475017876519822235957077275058485287,38483127561227945283667801237972723978339253902135676444982774078018125312635835032612815962692176239747104094404,343779079201188911346063293069800097384679285967448529951256380804039620802880,562241828958590876540869484637849501334246594580556124183954676473936545330213708972135252598346714560981,429102029690203679900280234786948563177416268156550715694891192268515640020901542427918562103580096093990090815014263213787544224832350174424189889405270515,1231722637532511400367879722740047345249201915109515824348275100228627251881285015698126271561329579328048470687518337588034142421822027864750591]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9892183208132984141505167755207713401466205426400787680414952520828082303443823659501341107260935044138674425551788219309799311788692749190376513355234314849901870607476515962522330132416575378517559015666465258148422718775304676799661321180529760113358092996050145376215280646105593284367782750769253075788535142943801318638391729187688707823343314054255114967467532667802477750685579221588245584920690879623861141515205691620378371383398487663872215835684425913060605534569567113601761020356386304949455572918057514609408985594560380977211374153118280640373816479262261079503137900951489602659386757728796187336773631313667042089515296089909604115340857728791427362774480371414064699663730249944403215228056090313660869324438808132407814237371551307924592962693732147836909017487025912133351237383233288222569358328671351064212264188427983117362625498434561491405197304469177320858568025944461605782123728480056812386934585431011127244888037558115771795821529417309022260367949185557061535493086616421201438320044506762152307584640671682413538234844017083203921565918817525254770329464848783548792036042492881589223706390834111972550431025469758709511535405945731315593514236063572595395658898362911315274600359448758366744610886675347858156978184117706032419213636834703394140830196074672454991445071309218590278987643721867139216222020824556732953311420349278643154165173932514296642869275542098220092411936730645760317694086144205845018077957981587726894854542693077709813366404300923208288305337258802466205020596951440854996936688275247913324806279145141116706932366994364265970986164502512874969364411729202371706611776801479103744146727047135181928056886628764145711791458305303302997633548995130646598201378766699494084732377745429161792841682490488379847684463954189349016353031324997757134489105656889690095695059540253359690148516720850790663501437763939797278137177511356738850330254993244959703441669959101619149094657722477216449515361282253429197797096364336760533791012784999216291652437215417465042826840807243966329142414000428270729762414290957164810854865518273832804981795440260577260949675568726323979599898788616776774008957158493409701510225882516558773536997662725208350108775823522684309490408417780385140382445262862351912130706759500889258343610627176381325694816380397034964733142453182415305887762675682553570653504724450359022828176299945241982523380352746497352816523282499149749564675962899918979026919053275848456076730890277936763427165025552505237909537485193715238825065801507726353001451180055659136059197199058305098277529530926946600400081709898625211629418210166534358120099517309576807772508788898500151114423583300585738095439764125149803918227861164737733525270778853159943952405458485120452397397013046927447707168532113334701035263589733391736120660190505162715372193881)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [68633035741175382234918179753811982513532352453030896007240119085524205241959839341608525623650794045,40891873363220617479537146535262790,329669314529125799799556358218620353095,7063966806840012286771105485233333423582390656615651495130644424702543,359576863383890665794647245082156153425,329669314608361218967845494937888504403,204455028367388523689588253435815959874415403892905877565732873706476529750622245875176199355560683286699827037688004459236538968,329669314529129430119150407204417845849,329668097554835395487708124712564963930,281815159004974887521081129528032770653,37731428802841881310192554410881578012657813285377751539987416433320002822371688378786944628665222425408065518178,22717170368645815765566354157222500,460759356236423840652011501259381715320174253231333663155507280485,30587131580516086306458065924110951,5062059176377825896,1168735094615077829624494930539,38944692687610242995666165464840812,4040908326202736129948345121390,369431539501621736680690307879170023812539809463010197785542341534353520154402869202556662684963378071501267032717935,281816538377208333949486903520113474160,247184888090968104863628024217348550580712782548253903201193295263561136665441211515419249,40891873363220617767767522686974578,4605885062281963779431526535574940562411277335920279377797223394559509418752851186960975783502176494509636211,250575704163212074376734539846481197684,16588297037752423262432919092252002749649004335984349157112579343673536609299918524476337429166709,562242102665333172335358698418885738961428712008695431567355517977039451469194196640679447960869197593207,12359480894965852105428767893878324622444580557197921892985,41965219629051380779548741829809582200277178336269690130262556359927118458,173312598954901592187634642730630946987979409040731885034815684108746494433492270734720631956789397412681814316194828619860163195,696941492394576843570261842038076074998397,1436887037817457748089497014806745706922935294725470846,21156363473348169950615999009530092887179962944217219343729997916822931916536407032832977779892611211164102103119612034431615,2613518134115282062584606098351729944869504,13634565030145194585845972088277159835375220777737631840899,9119523940463557581066283651870296433848878651738769026875419330454915155510115908710528739425640612840880775,329668097535019888836485723184371874440,30993730512961275047298244552407689,460610477334201814514514573,319035490404372013900430986895120415376,40891843652658051479079243971476113,19554471383339582966996650798103186,24502240283960079206180949076458132,249910522465864539920636754004606499477,30506001942105611731507565879409302,170161711170597270498566567052434946937,27585315147299159719305549067729814,562241828791708731268449728543227760750857031295229100091311055548614289342075582765899995642011614034925,562241828791708731268874776296250243482020569255217650662980623061265129547830234564557094547972195204078,1911610343346765706723101195249,27586265890089313814440288909933554,2367210966676279967430073236472,92450728745518083781496579123842873347402159471615]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3003484888292278587404427265052123557787954542914050812279086803122896695081960467737640338825343493846053789208359127964199811524684013441310489763032563120558869798159102776966418377871384937733622688750150313195570674249110443101396818527387389618922008967838524806028092896180983868515800614258338068542641368608369069695532194631732503615008394821030366190998276478144559275629042463897385465819163693180092315806756953537478820247475222819218909826397199999584257634266497000840139880034998457640982769280723036395086779246041471253752161399157429804688067402085057002788595430865080526660081697748915395328936799225790499481978447107923380201848171509913415048281988470042842946862395354506848027758728244429574059564515782859615807658474437150123161515911440106490194854009173288093174747739886812227413022541228131500886014989514839894604323643351903665123780889540283619375457960818197673782621019576160037982132327186649224000621334064411347989306429075839144441331908847204844227849140672491553601330497249954828011411270160621696313434178584218932210494105342987559550278229605620328700458743210545371189673114236935599848095316817379457622057075882198018040947088982762215237830200604929828161363789914728750198169765226579870503248780587617709834686443391414020407765308183491057251650960697686710829961606199670117422664225504446167487044866782635248858665429267928386861889758411012525835025041485528619217464343600471343228642904322973314575226366565531411279312086980514681040878588378698807841535121990025454174902532427838101477301911470805913480236892998486224501124441998648118323425044444403104447621955117035471067551838709516171346921220466226774734488495520533823821118701914352168453834999657004475644643263974308517900553614273866062811105940591872493335392171346087943156454779543408701787377999656902915323227196034428390947731070146929724670651144062679035889592939566970712218923038305572553771668665867766944647079058136432762035744174720359063022293102508532610719369271188744892893872744873545789642530994910003874427779490953288898417822019613245310555079312999409026137426392809502568685726615398488383926251522709880342173264663073780582531282122705850566137190439133490960873950104202882562061203787441203719690509916669591352132811522455335045610780954271984700123475491736338202944016766203874605279266313836673393262988119843205761811269441462609254567301420135656086334084041484680833453903345532785484740270058165237408784728845081347324748669288833532895683257389024924611579957860930214633033056549990774186431266556350220776659295575282463031933710031386361566184886799996794276945233636390792208308180991983162355994289989374315870445524005687832822020747319136846151607366942972616303481531493802931974147962305882250799915075752216087175784397590568552517873469400429918658368928261827893095468435197648298128054628641917334122824552112680228920240526171902501665789679984472269395564894317200484397747167847195145583862734116583786133274663859783755833751400172762612047358424590845601563785943657965178848872)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [247184888090968104532290279678067187504255166905720747052021202418399987564715733999434874,33103031866897103244466148121754753,1654198055548334252769737842097209161525721787443330499460388432341078561173622428869472042288,9119512739005316038895892329449640904367893253967193314850556459441527827645860712686805132583381825633762609,9119512739005316038895892329449640904367893253964380977107687684919048145762881909818009878897143598974876978,68633035741175382234918179753811982513532352453030896007240119085524205241952585786690837848602557747,303084186705946492017031811689645096273,21410109347354536209678390002103266839872159059,5120273553921439564649423420775,369546153927247477845391477975114857835,898206274649040663815769272687699967509293376744086956770550197851597624225466928170836490943574036299129,266530741340423424796327713621361048955,32535451272199866395522819577625983,3971619957828740174686186487192,319035490404367177754430598042698661273,59181496953337362791834,186107578301714797240720796375417273755,199441857395628586885373583855972386854611376429175366177736660636656675851512529948261791,329669314529118546244638725419421941154,22717170368645815495356973584661930,329668746621658106478532082114384903596,4991675296496933422904813272494,24345929857864817735030955060543504254713302786759253667778033092431762431113874128306,38944613459447729001544549563121075,898206274649040663815769272687699967509293376743547494390902869605566064548486489264043126536661440249268,181244089620647254530402479257503754628703964380600,146526913900098145605731018747100771460762824097215,266530984253918915104137666288164748738,898206274649040663815769272687699967509293376743547512353854698466077133109616944532307446261865712303606,157523659903766056666136142881540062715,679744884563948492516311589779830376781761958092659890263209752789910040527173436444351624774269215388769738570186239]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3085955525758484678931638981750904234060379321911847649832370565764403502640892806007166784605644676876429997134733702184729621392635587355365523034325280165453348634988010074212807612553868826926276633762962647509033829733086532486792501236358131831407898455936578751010727847394550975722667462460588484823701461401602784382371507223912695869402357801109492680206475903019161083909315061379949455983650528258921912100596708666575922138187246846531726354820658915404770685891881215664580301731403338977620412977589235502437965390542412716452953393155983552682804834816430724037150438649610599193296751641071355723597918481904918859487485405541163967201780240776549568370248007050484983952153448795828611314419145193113697645726019703024588395860237104204859177235593350846960194911438609952939415749517548806522602160665545544527543850869677651228351483078758936671178075819077704253669308093050207240196292513540797915889682498397622650622905134010124183687297912318518871468709457576855010250978742952425519865525479785009204699147205504366327283230615987679111359307687938742222509736996918071611489983070074171539437403230506792082361728850664450724090037783657837854520515864868322198709002975167556916597051669668984300060016078160990038692374508258668168868148031045176397367765164446760375569145490134199369384057175820646802431337920420718611704736814515294678437238900143622811665032838964137594838896085633733885608373536144681219357310272147784349770316085923272522202911581079618420238795883632528724168180988404172094578052371309105401629355534359353490263940611215359406435852325828238193992964711312493683828409628970398962266527818263868725736476114762602730114008847773650459562560398906870206684089460573063150361516498948224722641761596940670517144712344566561248977291009437280874924650258244909752445744902721822401310944128972687053986055358343592918812307328198871339337199545773547559745368340375638261530427124178065168905230098729614244535343511077475349598488441026318396239823929611460333803622900088645905310458436307526305339018811843301504956076251890647122256457813433326856588183544191565576516313785365826999252521946127693661402373680356836300749651557429637430038473904698301690626176332021813989254829150068534893504203262111571993802222444642466760338783511728131393402543689071125001195794084160299114549028282161562948616177978206242818995446437150778123648684432722018777012201892543426806478043956306710939046936525076978283124856904321884791615404418194232301691575051473786401451209972985271283448652928463672829125036160815219715385868554832213976030468633410271497012789155567033236099686127631732270078100082728642229165777900506189625034331273716952433020604245320164136171473450252626137153652304764193510864720066232733311546995213987986843738781654895132976612225212175648031370210114016889288657519254518548788753384074247822559171095382575699563956543378055229681315473137588266853860952573973503792)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [17886591608646533166635421320141224239601041111,30921036974397719368673511164451676255514367273271839813983961349976342232,329669314529127007691835871762069339866,4418377247255299946996218612094344103401130983065958954500127730672179457085773052812473394121193620260777415905498382067,2613518133871863435570917384523136175750900,1436839539058758855902695488711045253046835878170410741,2773090872810276149267370622711,15166031280432335234830746230989778681010962194,324950492454570718630873479693223137803325458751617300057274563081901485675416471473499656040034944145659769374166202548000145173,303082807343626236719224161600209698583,5084113544400501239179698295898683059066636500761765284436125228687506837627837936350409716250528166102443578734745337624,37731557252204759018265259488267326011814007476026957507771418629438847697830897948104148392506161870019890364185,575683031775436857495497584285843991459776425141757970348790208166223574216234156188618214464704743587610,36997581385003233618575237218320157,591067824356340682250093705315651422531900940863702012832706790538468605631852707508130025627540305687023950023999277,575683031775436857495497584285843991459776425141757970348790208166223574216234156188618214464704743587630,72151834027873618438732141761678724133634152305646357887723262707286412437193750161219905341756919138455719624495,1655305898862643779016312449829838001588293648456892211,36835223056044292600528628558708532,4605885064742620844807938251979202563989391085095771621934081609958009237856416992114976937068860024691998517,6863499027326025526,329668746621649643997866837304199888697,40242836246230291235576752327114554,1664287923442523240705803540253514760372867783187775291,1158554794541229148214929226010939093381381969015861643692496625525873265031920204060257907643813077166608227273155603653107673000779246657978172,319034273459794587054833357395172802367,4600125158151171306689043604035307902116395452800162810619709476610676940619197869395144898531052885173911846374173327168,610768827454549121127090551707024838222926923283723960880466068359462701831787402041227184516804710828109962372300609,2177967336576298782891137241784042115317570,372869224233628463099340224268924927812,36195346409515417037350375124598756599998885230421601159875529284938379188684439042944071766078292334736923726624526723825477,566724052806725640653267815163570214347289843152819372209190251762368406731513512407094704491618315124550,610768827454549121127090555781096790891899096151939625304242653271168099089583662895505292617834548473652770821488455,265863855356081474171412646872733990730,46773717453588222958269092213709175269722423410508,35569520300631869636430,591068576073478415582322840133774608318034100196828134282963861709234176501438574045373534911142551300229309972102995,2532112090638445676073719793008754468464585268986209896526986525476816263112906460332395500169100196161569645752601395028,2532112090638445676073719793004680396511916296813673005150164956988615944438738167663728069801432072768904026497835188054,2532112090638445676073719793008754468464585268986209896526986525403256477151343795131194842865885355347870167887788490583,4605885061461677926555119490655291781246867885591309556787902319025752656206109158457919301787766950562217818,309095714189263388192592748170013973201243318967975797100960239034713697754070518844242077961323149495130585965903707,309095714189263388192592748169516649964833532325820414852210791908087466395723201608621243603537225975623550339497820,309096916899942095336602029538939246995027009660379250088383523389777383332107954956009079422012613392062015839780701,4605885061461677926551140783362033634994172429969928512389736472195898328012815166149546440984754145705705311,319034273459798213832436400037683019617,2532112090638445676073720060043801601102410797390025431530754759462649376164715151029863777040229140929234038477205651298,42144900569352149482870005156689080178454837011565945075656117183001003994689226200666617991173705133128768156956765404118885,4715995398492096716708326932578567626824123322943851982754318934946631222458425668782630497338045192401436518,265865153430296107878031549120664584039,45516262685145087701931323194097513,309095714189263387919186407572137482654680540578273126431211433886536367993299223524817582680508395069696936587149162,4605885061461677999897367185541934479222608043495029317780292421169419267064373914959677493922890616320147307,4605885061461677999890403931642430033479534203903930135903445031794927903909512515323786186320733765214781292,4605885061461677999895377892596295332653986514502442034419890596566229876194612059052104855934840482818015085,37731520542787887911373061651354084687136828737756255482772165273971019468324179075798452739320041667040689373038,4605885064742620844816890798824346155969762172658464726202710120474070415143871511450269860816745557655666543,42144900569352901071565097306160511043787085439668931918687998060586373944624419779357786616610410681393028863930329028738928,4892628003063159413461057781617,562242376071645249220228558100206208169681198988919179926953847789834413036153991140409725991898077839218,566724052806725640653267815163570214347289843152819372209190251762368406731513512407094704491618315124595,4605885064742887851345519464395409452041126884806596350154079189035653493324292014287303958932870319401189237,4605885064742754352155774407515259763184491287799433681121431898237531803223803125554442668898493884270755702,169927165953675560397672152511597482324124772985731899893311889756777213993929731258364334923202475306938090282594092333358235511,318173759721617355850666307939331701586791025933330421474965278589314912154470499646440519358850401968575569923993235499027382136,780530556026401963947138364269696537388340635296425779591691580778647967043490027192720872494628814002327265498309194255206611356647353653247865,679722338298228260477988543916485838628739910582143538930596798313922465215631931497027516597850524988895871876841338,591067824356340682250093705311672108102730975687854963819041232284170278707897747189190361981880647767455667585138555,898206274649040663815769272687699967509293376743547503374388638705009603666177332323464573495816168259452,41649108592760665597577740786202402041952578422177167056413453293897590168870150009230781858439737427133011213984483166502781,4842027617127142868994134999425304671238079465893576464330070393716131404903437980423718644755607544822606526719421693822,74556741632636210981606088496770507548463766088660520142375923307100262493413199872594784026463435943085841956735,309095714281007814782403828111968208412381933646131423375528703213685748640208210042444048513203249793245642517233536,251163473982246397669533337663241754225058816112099528791544914233545263540816001003700098,2384862342304091316116979261187822574059396,319035490404367177754430670610466094986,539352691260300263113355527795070298247687797587271488586415822841735679776686229751129457039080645262870040599969677,96427464940358704184798752240799692157618844577001920717668241,2351393828441632140044590378300426490630430911842361384463847270440682797740517944623449974316534235878214066215574748607853021904789,33055330561455674273240760658213842797263496797329692212453331563074601636664941429768546978080051519888487180359994951450520,24502240283960522180240297238445977,335784373513518935011713406058909708043319180121069303942550085663076342749507263263541259727243785516516266342270115843334586268,6106183670026966745799271348531328948984071253284894293921,12383761323326509145981638241215526060431379279300268670889,10397647096151864660438971959683817949006559241956816863147,658248429428693166574631960217182406255923550749705403407404646318,96425650034615178558724779578675883878055367795878155068620720,38032207385335369303913024942703600439048298699809105048645296460692780789802741885349961573518282706593320648626,239227716308411518257804163707718054062647868492963183572973778788109435612515199990906807,1229755754784947779447401744033767956396624258151880054243715861081232219364065748970293937941954272182200,37731410423494065941478610933479675742274020879212066880043832026676509178846303890018086912710498230090902650809,4605885062828709674362775414050734631301532282037353576674058927482793482767415403304472852371631509921611706,227291958634576638846074989752194353900236920873826838354402643342673607684214398978113469,1023672718089551794574239265807528756111411192975815484991407212439892381316427410417170625183354207092674,8825944916158753759402360042355591037921034036092666607179499100311818353376244743978377930076029429521858499,36195346409515417037350375124799042051761489261668325417127744108589759693754909683657288864050044289396917521992779783323589,135891329333267851365932001692047775260493897056279903861744080444419298191347257257853595600187572169,303082807343626236719224181391418998730,2482854357758986143294029142626666480418765,3083579673897667822811288563245335408399418950878954411676132916261064402839960929386405444067206201956488998793170518870853111267279,2177945404152109065830500916058021631115216,37731410423494065941478610933479675742274020879212066880411630956484322504852307176534161116778995619414967173075,1436881191855509914873668373020033527837861288543010772,265863855316467392914280478077841063894,265863855316467392913848125915469987800,75911887421273656621938126591557486646267343762761656262967818658518876191120101421883181197559743492168933195746,29202602088429140412316443380614053867509231991249722872921065947471328361319322107878,469167867686245262187138799803268381542472919709858436452720087298449818115765616383589077819716960703207414060662761,13561032177100600021218191779977568000256741944148860878826,16855295421221669289636529312625782970338121227397158984976883374818198700803952454476631047159789,6106135773694237674456717153786122796818740557314171355129,6991146025554247680671688837461887302275462611325839479074356860865267530756992757933227734074034983465500667,561516319855860092604817668223837045168019738447812373608226717616355720233164613951720543399488603374462666585686015]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 329942383736911647776977388586792894736966370126065432870647374659666541163069335666041030023357181170971203807988194111452153727570750567800263940698155751950527355718526224721613504874996291528598124887255667570415671961856410475994507173272246302006453725514479617632463972989652793059923604080049496507582208489918274702705597063036286906117426928908620310780524779044507823686010074344396332403761968452667958702746188638378581434866283297342377603095047594052521108907538796639824252163715278894092545900164345334510305517070258815256288622457704873480091762962022898549912487367196378035753157552223392893589268008784720725339783943562574557906859921287903349674880940111265399484871611761230027133889998775913684965091361534242418969404108616690483087557017600187387014726162993871145787495099243853230127287023129268829743180137607479193800969516158635452892967810537373163417602513563623196160565367460169198340557201646325747884676704445357996835906875122641462521295535184226544389049401550918625515421159156845815329411544840773842518138469928489181214795331850744736131820394831913017221586340956945544031126653940707829791698237657703006245201485528313552724910593284425184943907227939932366511707969064218431157658364993782633548288741124303659707195088821325079600950127201523218057701600211963816545401333699468070366779217186855377096185088709303567369170696644830210751368893292659462639163478225389296982000777065094849687807002352849953768638020067482358694306558969587576174286247259912729327820737037117948050134715415228326156842324480198206934960175641150664373932119407394482580606074917965550221667011353727439767080332583802440624181982429523063076767485193104178834221232537092914760476366435861433244385041212491517818724301693249793115175247300636281823317603937728159496558753592080233874970448016949201422562425436409987073387048829058627286068177866054036721880850264663994601379055984034825852625850138429938068271761961656428310519613114778007410693141547160350611166458445273289798357589945908986434066889355079060941871982379365880499662035182017733104253317673844406264822350676295676739284208925908798324498867745564354217045029999486514484470368383569676815214361568675596053337671788956142097777932369687309916647893298925844141788417930560883992795144752995467217753736660773103790636742002292321151879731542604662294577342280186380940250872769022098001423707542314280158309516156859161772228459862614705290089222575297311111674307050976561412768905075203011995983245864102110937781348947298229008173321303843333346583266691337391006263549927121561968140761278941738865686574645710608748639621025420645452244764425132068771848532436078518784587806123159830258767550487981314754707033404354242002809599943752746385203757500378959372743872738369614514488978807417896210297487964905126273709277040390186329160262098758469485359926155506445281159206742812363964259228760302283036240190792105229205217275990460209597930530859798775298849941866740211085273897061382355544972475684836262266455039063309030920352475409316960306489727916717564571000427606428141324525677167246759325205999668798141727122965257733201528343957965962464438412436421614965977407100564934376149698236653921970288648415916623064611436196682247849857036935034447521451619361145406603611239439888331014806171840359441719541168995504344230730314274262570649624)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [91605277188718248451595604002610404414655221313923486396727555,281815159004983351034890169644871860484,265865153628366514163548266922137633029,853411380072539997097932282802519271495888158227390973815066354717939364257700794378055356515663223046408,5568291553405878225773339521259239308265939062214511003289595100645553713544974194554164282721079083475502945831378600293,6991146023366529676121050538609304223308680944019028432022074016222838115388526343681767362318375397248582142,6991146025280841315628384770171675093704613121529640678631372023296137946197840782654780520530182448271704575]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 29740701785393598188195218897224649383926531613492344102057188481192169347956147610872376481883932764131569442540106270650637544381248033640228611555801601973055585057797954351021278397958082712828465169829798893867589259905317147118100268737135282497012242968888172257213290091980099578916865082493981898446569732658732584379145757447178226012552490372513237249968551054074281169811454891006969112003747953336994889142395183609122384862286073607977232358247403375278906843158035337738176882112928886515606557709107800041875491163617135870488452829727113898483267660181841621155555469786037548887051874242223902458619167293992514032874312674251366854021451744085423224180282114417955054269716240764837559117009390274733764767790266453071568953700182783223865995241630434172973986101557412622147412327890277650779222385338965184160777980516138274062956439180899264410841353952730969898612267424194554378105343057721148371845977222912549017800812537793209207950571542750202926116169896287518068952672331354816222063321660578739026785301246952809326783441387457468213615990923391593640790232078551591989096472116700573209263611216091429562131122463353081634284078026683431273936394138814130522287870967022043861610264186921908296575284907801199106736551309454585363995723460464957817657473123471321344459921813539215483299038246772125686085108308025026964110834151168996601840048446583306655070028331952964024915396713713152542404137318990170529404937350386837831106449976512799988965611190208358539811992686915638119988802154453900614106423899901876878204482104303411517684283564617491252258014258542513512795703846924826437046086651269674661721213465919393836582404920610365371333735872879155581575997654674462825547185382577241065576610107779022092499627881672749356334520984313539016949030293763425803049393491524029250778859786454012958620483924061649092222018095864448838767340117360735059177079199107908071309505162042380390959906451199432573752476992611242434582116342036231444485174316159166275373885808534716171660351430486370432693411227107455248639986309874849232241848482912086083292708082145933706763900080845746801629308403048867108303033635215857604487514412327045829933696369434894435826704533501762011298377765604814958583660375306522198811325390119767545237018740772609711944756760182969604177720399787667139337271710555070963864824691204486269659736301572050349705736244763137857369680488543773513395301402364713148921034434432714733926548881355534239340189150012446819302604239405991033356750422690871806791255538958738442502583131367062374841460159009444990902996263440248347670480463142360653181799165603729125152857941767113364486769434912044516347833887668966365383097607996032339048129230326256028218082788113822169777506499109157999286866714576223509109526650329925854769491351144001104182248836)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [303082807343625028236126404740601102875,265862232476089329897201837201166975521,1393964738477470030268960284985138249744932,1312278361224503810216120075756220161737255,74556741632635117356243698483506620294142886642619289068714952591160229632831102740864258501271235753425743495724,2482857681396803834233300215789814867575341,30505982130226771129770626296103486,335792636662681930708026726229197919093422331615873447928933582300452971280552372551630297280852290394285028083559899013002150468,22898081748145800155174220572181434113321525018413688568363175796845414840435747588826079712770956759848145830063481801930309887483560518,93418447403906100664629017381284607488127011282505678356347539895471329272805968738064710095353494016202052321114688000025776043359532597831,335774127095555803747256072598659157120122000850924508606065504714937478289096606177888105447500619084522176501441761207109403208,562241828791708731268449802654688442871283922746013933773586160446107975943255044189301964078756074209876,4605885061461677926551140176226121816071020836576036643650557886304486260324436947325639496577374641348264534,522114313512661542899462703327589194448746767315489421393965587933365427753630208801615571292987000804012589920141912,562244016509688836479171837480495601368003920878785251812434391270316186270404629137290608050318505787993,65838951569860871962079532201546652440652459239398245212656016790101549210530910819575318014439058745845159674459,68633035741175382234918183372866964812239365245941855646233371056029092434031690671163117439375491676,4418377247255299931317184463451999639273428283140799472640209260064631332922890827272759021550502808020791880643246146141,75759195452936012136633668778756394790320883731219705619282601623608092468592852958852047355790821287900683027038,562241828791708731268449728543228092075144641538825247297284147423390818115451229202024212312513413497439,68633035741175382234918183372866964812239365245941855646233371056029092434031690671163117439375491680,562241828791708731268449758190526175741864880095295143833591103937021884896568048884961622487872160514657,4418377246503509428499608930840705050284537517097506907186779744977607316000379932991773774617334974012656577274473202274,529502189674498946220218090171629466690882629094370422518997204247326142532631250252099796259149597052975050276323940,4605902984888343053979709160161882414902522251015172194704709502872264015667229581455205137509214948478272101,4605902984888276263644117105032085845105290684324027639159017984154478157894176150001148497225292607245107814,4605885061461677967297828310290652653184403182771460085697600670801888793532232435858064872942377162669933160,4605889544778917881612112348001357943494733612458850226151131115460309714552560536828508703732961715844924009,562241828791708731268449802660116749247915695312300132390500133158842285223156916467356953252417377518186,562241828791708731268449802654688442871283923550071449156550565807144509777994751191651178069820235170411,562241828791708731268449802654688442911728782073141927790415397772674243266418669185812679759556740498028,674797087523678950576286789916786687219723596210607795953438574137237051883286542324557949672927757087769056717685357,5084119701264729691683803545171331327294555288386197867816364467713086743889569733612104976429850790274065788339717522030,4418377247255299931317184463451999639273428281331106326077986220319673279279431064063953937247642072491158907504203776623,539352691315344229897117244073730424693758058544623293857794920506547820858077303595447991112803137925581819663729264,4418377247255299931317184463451996655151862381884289052963885297231868567755407581573677767516799920493250658872890344050,620620080720792197871651507782687853249362946321014632710409988877918912749333215625467178299210536839121954620424820,620620080720792197871651528154042809442669320776083477399146535187496254887213900835992951869050092533344297170354805,780530556071907025060332711313097678922848683374778956231127033067916391232766256592978458766388699725555966103671864217615918652609133912638070,4418377247255299931317184463451996655151847559591909655054833632277008457533551268746588363852353740683212427407434826359,37731410423494065941478606954165246572308845032163051607596573326667018125391359714060648624725384530925503758968,620619329150458533118353495569390932170444712932441301769904575110736919887477510909421875466365292262833986996388473,4605902984888276247346833433626380759997926618834487661792541761571414345219947787873534864227894321976820346,75759195452936011969751528479690478889402932512538967405039192053928260523680640376928359343199341230310465585788,10589736369571018505038339932439550193942922462495140744976383055057694100882581932705787549802106573983811845427309142546505660495126330190080361085,539352691315353192703841554743123164955693684071427444236668545257417180083714885463322840768716852442789715653018238,4277160456295723359432398465659612173197392172312397161788593912977970613279435984192084693300287801528948895214546829951,522114313512661542899462703327589194448746767315489421393362986166768306400301973016987635317041174681344042606903936,4605885061461677926555119490655291781246867885591309188988972511212426650202822642383715233290377626497696385,620619329150451811423303014630598910924599284888464141018956511168713087462983736286188866536215017104298161215750786,522114313512661542899462703331568508877914018282772423245473808069327204965457388596677288022003638639904223079285379,578754697419967407496256505284356543217813522341681560746964276294318079733832376576636614169736015807043387732902534,4418377247255299931317184463476445562959151343726254140485642796882205456232122650243400243270867894526340959311331705479,14136488677255578924309464902566533930723814284229874423301717830653821577,76661035786802385772816861714926347078626721212811564723866597565728017050048422698329870509873288173105881137802,2700651025596312709157696959761370859455115,308696861353046509251185223310993436691536130124992241120133261738915589227500329038065377536855900031015908820160121337408930445,335774127095555803747256072598659157120122000850924508606065504713291973731775400135733136264943268579539440635808181343760794254,91605277188717517923827951332857501565724270106880457574728337,84415795508103301034608657880075518614,1113262507776663966478831728854705052775243785116328698228125166786814930675268665851176118302882988049086,448744707056250947868010315786305451563308741291016131203848271704322742698700,12848825784180769315349635791608085257400074605368103486166,3774540646288784102621278218316855011578319207369169770806459404239576,16855295421221669341529478246706394903956662653533564395218988706671425073808802604560388985471714,11449101950999466320508652439543482038805863271073516083009847105164512872801201880773656081532993999983744229934268641712144280719999735,2429028579629058427862829299656527192596717696591041828614237029398510863468125753550770119058090890965533587282380592678853090067200,11630811632072954832725995251669412940953292828189939802257699410182620422172268643083672123548839982781909440846309074173926370722300704,4842033775193935184932612721441675860701927409673800461700099381169124899312205540748600361002868501565122271808726352728,40988052623969214324616219799641010390639892681997620679451355555419990580269786209072107739963686180453576226568242739659610,99641340552958771874355237487744262831308378163436763891385268,591067824484807961719074665063558172876790150626606239249017613462708937328873175419505148074333858842360813858178031,324943386102896369950457560769576378145193197683994210509379490718983095845745825027055614397266149267608173318924451440979198975]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1131664760054167815192089109844622743542486719773957968278362767677351597731269862878977308400468672391545339684577692109959633824866175226498128325214021017330722664732720579568033489637094880980836159677011574421329152534980476306645756682678826668732673488300225237331106748528843710071139381456079764847107350185105739568782978933764518460380421184910649257976327551054735735522786138150401373489625102523011300176401974503718698387503706471244757255325283358269897004929260501133833775072484909035417029070989859800181017555628977950212029967315306869542737347085479329869242052451598634254748837769489242995954575051859015911171033646731867215212292873075367047416256786497400633791813382970612437308017172520376226810214198547151281587965624350063810264101412857056654386755867853630366968151691847599396156242547851565996823732530898315532313957021701864724929372519544602122708547438179631544681098370164779546666034095998146976831161726693604358880645111830002682654553528580816391021489841690253335054080611023913689476290179207176956870850226468032654344495950131572004399765141056909365467709050164285437424356894360177424622884458662958381749538829147376770508200811927253684571438300242629263839278800198789339660394367361383982513242069114049918490274990867908235747594803982335706290570114479547206400668328011810169787122008451700358857758117675114125894732720349270700413408411777054893380685641585969139795172084871223807692346399187116291624405171103081014838999373194620568645958872233795826226173540486719848652951677256563127857794425759305728796432005219761975686684761082243372721576150412153586355490750889106861156553851637261954505956574211875104811569590367704956555935479269355077134237111956319563769459474555449359287414975489029183867843014444980506995759600860974526201621418988269882045279725186270212115727186454738321762686034401202933798398263487033928958350938921508342074430670954012841764632628955739103002993967861575934982896234536694418125661242705251891972255248161768470319404502020188145436405563102822654173324453441969604948285195966317163528399396712925773104263054906156408698846785128371317609941590017469537610649284599740230539228306520137392459234864491347073673570983665175776324869592517871136449154807621668958192059331590892819503794930462502934152208414074445362194174906224837454429010235002062378719696399559168089562222847922064574658109107713283670303192638096916017840594710190394256646202509191290426273815303944531936422664904137461848689195519558817555140195506382982295672184258826506777482752059881384941608780299331646459292797611630714065515910609991976239583162925122742469806572664595457935148448232624292670414113258961326014307086317957381424128549233511009451420187014520381492626994122609194537090271701399861238092086848402625092990955029887249235695192494460093406801562891620235532243700976226002796879770541759158532956611068738622330714933070571953486413981387697244802541730782698855907490077403615337337304577570811658257653334846606921152616788282654534893376517206714421378859787014221954339081938181101505431299947568432389147236270592788281839300711930180460837851726039873912819997738575005370833065286363389103408044497691515553921621650768450363518946552080009573106720)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [43812183766214290191744773118280709,562241828791708731268935484699132297515486802440149188579229692747147200165374550614176162003056337208515,8807596927230666313316821173444712984956325045208639321046953442213158273227807223183213551386045574340003130,591067824356351881520951027582881564407570785648364490496067912144880371369877738984385409249387278859281527698736565,35038498457974565760470208230950577968970724456632088094652266744914295048457547974917145829360825690225367745985017418991103]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 23723300781544507059227218957899016735852199196255895349119414812591473159090695109658926888239404273284261843942314553293365353582567393296274173387590717236824632656938444397893107252847152920788305271833918034355535272559568642807024301598557261787286504766076537754409310013280676297670872450172445490456616657775693795979052588979901458531038889763585213176683138281580031578408568054454663545266054113738873409536142738753235978175804552704046886840940407953585021138342450135334056781112644651483986926778297981585972151522549127528527200020368038029735155677816065299313469785831700823050356286385897541727527841298844995754868232668081743428129710439705904882511576257315074568066795323512793647583152485761570514391589609295296264796084428875676696981484097408218327896599321665898673051344177053631281743594204602053557323282981498570632073982725930595900505059273757943509629044074303706448004409729586965694379230152748704792015974705963510296430419841372756667756975462230224954100159584500518694175432334084056110998842560585374181612963259121798559693157178776387452972748040115155869904425714313401578624044283453281648564568149363766940425587036744637297188799252131582156794420303358189950715416776667222405960113463599077435752206412162318980591979847440712727174612039607525516620468435842357349408862490473003025857422784373237594499421557141117604021588523383068784983174203661519762227932811747849151818118068346576494214181705359999120923389817295550477390562107610370715402469323414233209201193017530011551238552969632895998438924260854606043017796805964563671668639988030409545477405917646402352119592443854345260976533444962356985776260122455916067190155840593290494763912122844278236610915745049979185491746200996075088773066711804289884469990667617967638721746980503223676111237729594971570001064054626390720860592701037577675778024768333461451547555369888786474382287426517961773922198805806157218620443512619704547997924208492659675604373141899090857463705643217516328685589195243106899670488215762180547769021976137621697608909466102771951913178266725486797005404895273992723178360673820591325896591520268718630879444268857921383691879797443846771226669067893329970240288732672747414908521486343550602392244694626014670237133813929538691837013467303962688295803102020151112421068911714559224361579897942666971346285358166211132381095090074681170308039313424030905267113297377625376873485042717594119061789318999869914894718885751881579741507917461653025012339088156217284621745080660732623518502905284539488668235710837988597199833720081069584204561503019828752941867830941603387204532326062053749604101066724869769126246829261052004623454707131715373878921473098875028199076173601337870099241034509717040030697149189617515403736781)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [8378056120748948026723410614479001771671429742801623047758803599307153960198994911041469378840504]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 441 s27 17920 (Replay.Compact.unpack 441 17920 15508762735240100019906154053710326107822061738667431314701546578795660495529454604337103377280132592139244460429167715185793209103979972094396674407923963431079262307963477779211933552526131048140138439550466136355641097551059189105637701064476567920620812094897641442511810873706754993987293605949853287697605571434837137756931238243083821263388329803681379026009753339634090345832102456285645584207802122703229162122474396023448312158996767180803710528083955363687596702001141442289842917448255203449223569683562103282406154414154944867498169792134062715207922781993794342225093076340011443336116918204243110382512570651305592346560031668566192830531230570310261013448231254405376707223818121774988641713503809032675232399328767752920966046621410054440770662356062960012911278051523601371087441382912871721099666242521625390665007727733192714333923622602878822486954569895801311299200873486580559790042331065150762089434206207816080923793327712319783817754705498487101052762836655367163910069817401652952899858475486874254381382613180414907897250557413648754141511441948019898179063522342809076924138851437610985033378536608670844596773053327061320655314471080126125213365729487829070775478775352821019207455034591159229889104058385207084883891963628768272424966307238578241975015129275193965497912710207555292890675371146809302581595470488149017751419328821247719414896897805007274258413993731162556103058464312859504577432743891348137911824771982239876432925391772054081851532129522573193759926092612851414123777607681480332324576741459312219654213171467286504386184042386384263834371994088233557516050801272891813895026761221382821920380932805632646427284848431754751453619658908672036928364398128685303873899680754959087018224146459013060780639393149521927403486050863163677222042345759934811330147349725344809431320756553388203397756414995377020731163264719308138239324201047744382294969974198799819962988836562932080641067149922359265195672520673602953351388910826499890353827488146209889480850839677579496518452098057060756044700681887769163324942018165114854619796997397448773253162573188926589151348431524394540028038005385918639615982897311587935222865904870731289372583399879493248416300858046789749110941438843024982175489073973146665331874851147400546586881374083161948272625841789538644181827872005584657819312742233702390240994217130707225922961724043431066666522328448599733345275830740432782129613434715801798899740507104230331618296314653712172)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036752395205981726945088353565343571682330445886850431429119008858767368 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 18360
  rw [show get s28 18360 = 3622036752395205981726945088353565343571682330445886850431429119008858767368 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036752395205981726945088353565343571682330445886850431429119008858767368)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = false)
    (b88 : f 88 = false)
    (b90 : f 90 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036752395205981726945088353565343571682330445886850431429119008858767368 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036752395205981726945088353565343571682330445886850431429119008858767368 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=169 ∨ z.val=172 ∨ z.val=176 ∨ z.val=181 ∨ z.val=193 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b65,b77,b84,b86,b88,b90,b96,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b86 : total t p u 86 = false := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b88 : total t p u 88 = false := by
    have eq : total t p u 88 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b90 : total t p u 90 = true := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b65 b77 b84 b86 b88 b90 b96 b102 b112 b113 b120 b125
