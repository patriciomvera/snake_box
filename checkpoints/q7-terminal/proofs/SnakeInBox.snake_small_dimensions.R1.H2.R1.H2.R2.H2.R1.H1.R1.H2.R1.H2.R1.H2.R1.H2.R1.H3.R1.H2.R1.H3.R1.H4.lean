import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 40133315338247))) (.fork (.fork (leaf 40133852209159) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 44535120011273) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 84114854322197))))) (.fork (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 84118612484121) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 18144022437905) (leaf 18143888220177))) (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4227361)) (.fork (leaf 4342049) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 4358439) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 66528305684533) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 66528439902263)) (.fork (leaf 66524279136309) (.fork (leaf 66524279119897) (leaf 772530199529286403885239697432)))) (.fork (.fork (leaf 772530197463219540782976663576) (leaf 4358457)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216607263) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4391239))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4276553)) (.fork (leaf 4342089) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 51132458639373) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (leaf 43435743043599))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4391247)))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 44535523123217)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 63227757764691) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 119305132515401)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 69825364418639)))) (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4358501) (leaf 61029942616163)) (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4211047) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 67627952005219)) (.fork (leaf 63228563054643) (.fork (leaf 68727597867123) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 69827243729007) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 965653078595662189055595044870) (leaf 4538759)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261243017) (leaf 101716168220809))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4424077)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 113811198828687) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 88520417992841)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 119311307055253) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 88520954929289)))) (.fork (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 123708011454497)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4571565) (leaf 105015105904807))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4473269) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 4407735) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 105016045559963)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691421881) (leaf 141300197744829)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4506053))))) (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)))) (.fork (.fork (leaf 122609976598727) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121510062301381) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 122609439695047) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132506252353741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))))) (.fork (.fork (.fork (leaf 134704738771141) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614550))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4489695) (.fork (leaf 4587999) (leaf 123710025179297)))) (.fork (.fork (leaf 123710025113761) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606032564323)) (.fork (leaf 129208120270947) (leaf 133606166782051))) (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 132507192107241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4588029) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 137998977949721) (leaf 138000991215671))) (.fork (.fork (leaf 9663807499) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 98965710602256)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12885426211)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13825761358) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 136355548954736)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2727947)) (.fork (leaf 2728075) (.fork (leaf 2744331) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 1 37 0 (by decide)),⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 2236563)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2695315) (.fork (leaf 3022995) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (leaf 4169875))) (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2727971) (.fork (leaf 2744355) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29327999022))))) (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 22348726324) (leaf 24764645428)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28522741812)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 33891450932))) (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 22080389184))))) (.fork (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 23959437376)))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28791275584) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 29462364224) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2695235) (.fork (leaf 2728003) (leaf 2728131)))) (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 21 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3121219)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3579971) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 24764842060) (leaf 30133551180)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 0 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 27449213006)))) (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 24764923990)))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 32281116758)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 22349217904)) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30939152496) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 18322784380)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26107412604))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 40133315338247))) (.fork (.fork (leaf 40133852209159) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 44535120011273) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 84114854322197))))) (.fork (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 84118612484121) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 18144022437905) (leaf 18143888220177))) (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4227361)) (.fork (leaf 4342049) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 4358439) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 66528305684533) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 66528439902263)) (.fork (leaf 66524279136309) (.fork (leaf 66524279119897) (leaf 772530199529286403885239697432)))) (.fork (.fork (leaf 772530197463219540782976663576) (leaf 4358457)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216607263) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 56630151028807))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 4391239))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4276553)) (.fork (leaf 4342089) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 51132458639373) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (leaf 43435743043599))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4391247)))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 44535523123217)))))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 63227757764691) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 119305132515401)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 69825364418639)))) (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4358501) (leaf 61029942616163)) (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4211047) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 67627952005219)) (.fork (leaf 63228563054643) (.fork (leaf 68727597867123) (leaf 66528306159701)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 69827243729007) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 965653078595662189055595044870) (leaf 4538759)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261243017) (leaf 101716168220809))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4424077)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 113811198828687) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 88520417992841)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 119311307055253) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 88520954929289)))) (.fork (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 123708011454497)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267)))))) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4571565) (leaf 105015105904807))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4473269) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 4407735) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 105016045559963)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691421881) (leaf 141300197744829)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4506053))))) (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)))) (.fork (.fork (leaf 122609976598727) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121510062301381) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 122609439695047) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132506252353741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))))) (.fork (.fork (.fork (leaf 134704738771141) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614550))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4489695) (.fork (leaf 4587999) (leaf 123710025179297)))) (.fork (.fork (leaf 123710025113761) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606032564323)) (.fork (leaf 129208120270947) (leaf 133606166782051))) (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 132507192107241)))))) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4588029) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 137998977949721) (leaf 138000991215671))) (.fork (.fork (leaf 9663807499) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 98965710602256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12885426211)))))) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13825761358) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 105565196386356)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 136355548954736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2727947)) (.fork (leaf 2728075) (.fork (leaf 2744331) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491)))))) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 2236563)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2695315) (.fork (leaf 3022995) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (leaf 4169875))) (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2727971) (.fork (leaf 2744355) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515)))))) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29327999022))))) (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 22348726324) (leaf 24764645428)) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28522741812))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 33891450932))) (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 22080389184))))) (.fork (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 23959437376)))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128)))))) (.fork (.fork (.fork (.fork (leaf 28791275584) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 29462364224) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2695235) (.fork (leaf 2728003) (leaf 2728131)))) (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3121219)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3579971) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 24764842060) (leaf 30133551180)))))) (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 27449213006)))) (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 24764907604))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 24764923990)))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 32281116758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 22349217904)) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30939152496) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 18322784380)))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26107412604))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,513829190448619188720340998,37192959956870736809995,29856974738307892275596510602104845,244597423605448176702958263867608043538,51427902872695093974272746976230407924914214226010819558379557,244597423605448176703030374238472605766,29858083935002714665165517558812745,297767599082865471574570125482344321112,337644682622688423273183280481670402187,337644439144631823594504201035474407574,26611551472501694385986224773140666,20771693305280312827445610525757628,297767599082865471574570125480465273021,200727545178449032575217684647669960899,1911588589766211018007340781794,165507141555467198564060945406833201379,2535586541190792238241093783780,3644649027684030516660369002725,90988825694780253452124697431485980123169988546798,4476666847251496850742612988150,204715715923834479875035254791665914105,26611551468874179003327384360587516,180786690887054981592196098807461843201,149553809140661558738983695400130842886,2795589178279578608743152335584827031729545696354209435921,38944762041267400733681391961641250,252573765135816230549585931142220648741,42512821916204311943080085215842599,694494260031045305145744858446818013425355408697495872,93546453467526608187569197634639948362940459422024,30830520495764038548345119040770379,180786690887057399296261342489443832145,225985959915699185630443369616426799446,3383843584024670548159622452643726438852962690090276711836804294381911,252573765106100831984798803976665862490,16227383606804815303860664960029019,2341300876828104719811335405163223560130908,180786690887057399296261375476134842718,4536095224758256227553485590879,32886730854116157514563312765433374896712696566115,297767599241321796603098800669432222053,4496476306026850073976747790694,329669314529127012267222960764056244583,20771524945435118148133764784984425,40161567950068951842328705229721964,27720446678178714866677954114766324045267107949754834884739458069309428081,334986226631124635566015799560618381682,14929438218943998222206473618592117,124843189690369988187210094411043176294390294765143525528856586447859211586188615508824448,742378534301085783275870816942415801291127956189221259,227088549579581644343775638809063878011791940423702327047469308081271261630868,4512193731234387650256232313994779795652781900015327449505,2228544765874996820930859536813,421294366539620565985824102665204866206720090355503798450158571975,227088549579583289848332960015106032980974497774217218140975816640336942600698,6277796229646711809142929334667483207901713780301100225023]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 182217543668421699893275171982924434199984830463840940976854601884095753846479280200956697274324169202712357019472620593415448729763521257384804177657082603116292662312388179189100855291905145194565934050348537375661658910706661466876880649150510920579675757359029381932695958298325999341752252573679627581185209425776572714040188125093739029089554156787139582576992281532358259870236042904438473497787782644866260660042167039383874106692207692501698938107565265784540425477591951893974806604153576882256971342376237073894267458596818158935696214985342768964315445551844945239755453812226742126720623893705911074104140496322605762504800829049691117239048775918084259284985993199048582193403307755348618900552608519799924397363433236718308814688863038747315319293083521152712282099447714812335134088073858235050770305776687929165340521556268033392728560190084191316543069461562576023294638103691533465115971461397144584614309044113299392044597647006473970054729693934370201767232844263940561989846794373913496630033399799764583941899598592082311773013945169977070869007468025847640670587560990261247200741618366090316138484420028967307150386222904885818130476623882764089132991035616259064332799749513248857116210686948624478164816866549687565395039189710090227754707328525633000189130373203559433338263155038703665347310504746907415661933864226528622519513504348201791750221106311107317866838016127976991776182144039508956257461210282031926246636386807228809092061681469764271627351990638592243172620112198321374102684898541055339179494876320013418498947716163844474356447126024455215256086594886732268318501204010591227457980969353928844763554872009341405561399272975148658205275254582942058677904866556830089356944518479118478128372468339747048497152223764812513089076162356224170921457891826476443566168219581499387457065960771081735823120355454727901078154126648929328236206412714708830157309001072126959570500373793282375922910880457613228239471928726586324459608250673746976970672294651902663371349151078922355788246741547680985006382240880670530039544656612380668880949249897672040629323249715700594129627220259052054027456804673760383494359822667469147381384168305791848048716617184618053818448372494086798125173955367634356355894512505851046819634693643865779730839172223295942110010087939244814093369985940581102114192581451777894843161188437544628706803112281762648438248036753901456767929643963751371736483388611953999149995221955005264989339370217660148086787871507537786458520820604899654668462265028073852967868324781976787636513310760204047772251151636993224824278470203647885216678333516584032153352221223198486530064145609064829524044007147314551467140018131996985473565837331809871651630689262178415690493644322374618162984078658721858339918421042670049066935208100532135207441728182123277076793365825407037049201890970805840425058387423618992811956802770133862629248869468475032748784986254744483401916135169362547444231123218063336150182062019888138705093409130158261373439433367335210804620909954320011364954)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3383843584024670548159622452643726438366145240678297351233903602176654,3383843584024670548159622452643726438366155149041693772535472684536604,9220235562615784261730175937934019115115461842405218358070,227087666263917018611809184579232953283958795852244668944694783710095027213138,36754123136655471211105567013671771,38944762046103104174287087970194330,15361086216844932190568289177613140800523291372189137764382592803366420254065998173145,15361086226797692336622533813150142041985336029484196241756194949878800410900086133743,228898021829810971231768703010349459190274221173629932194125120348710104503291,227088549579556959766498054130418408848190227581604117855090871906466976535551]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 17858448495151172024858723723010542308207033524897917300500795045260196356793751754089915010449226742810246177950981867525630455589879738795997581929868378837981183719209200274806655247944513975248454152497092645716848927175354450331257972462604079722493186619040541172833060662567702342750836721273252444776946788662683417693552560962403337557615501111008104901733659295745380846321356342795135569597221915329322264432615402709063798918947824357603889628555743109878568227595319462806317351253144944873545030098800000815017460632763697899909330315970677927363877130962371202997236481192290177463198161122553014585921487966360170234901980888425656921698529480611431942940182697800931800273692888740526899916657833192696435709118267733718653249623624803693958402661843126806957536634083989448370298819839002285470819179454362123389280052698900971244014876223450172280867429639709047091703687177780743061000678144206973407610364388601648754324237763143187298232587858027786988268174861899724835184317156975627642819843620355364443721009185886795023441138959167291807125149375470131747077187360491518540268717984986986180547371619541824770632103825249781712657429588147845488231853087647535272391704007513945647210108196731940052791039032337787910322059275125591621088519501914855874147821066444831179245564698387468380427473396713243567162984984633952484687018874873348104645972758200395395722777443638345024784905708241198345728223740167658045865979880767039290664024448886580659070513837392394233972706850525644888073873373036158249420438483270345249625796036907882431849272873656662604337639961298556137471629503533995407194849056875112273395313479113995497553149199479769475717187945075256407975856458363007001748415359964201813251533706992895086835006027903092711260936558345197046280898051097066034856352350052288059755875711492262657355949332398075922900740517158618150412062068171863035977169694936557662186421684440270966686478282204737461120765847183297576086853185291501942084816316202598130904727217082008071456840258827131869196452848518293510152294832814271397664572788212983551357423383445660107641398746879463033324753400699464354650855207986468961026047634913986727264921213479350287661603332764137053428463389846357758866166688753952428774895156295807228438495549818526868191684131421197680300094862094336243789502415640175113276438956376315450659930657675097746809633340389100533372379643861322866611359899499453887748655340346056493962254166580836421074838688046963608194510595130361650328854672030580260320902779189653057561329189313101578160661896654756578039947294788007411462951592361875063802348854178233267259957755050946280971418088105165610218094141371987758133089800523272675434359044031787944988970441124205321121735577446071351383217907032832434135415392440)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22068687851214777970012097658524746,40891873363221060489675871935042636,43567269502090665129625028923593807,297767599082865470393924452771432502352,4753999269073820604872522732627,281811994949073091083036218040371123284,34400878286054996355003299541554263,140940973145,145237709914,3644650234838908657026756777053,19982861662626053416401790695795479808386798687,281815159004971260743622292214492959842,337644439194149424428049649083057312869,3644650234838908665822849799270,337644682622678749505226878858565653609,42269670743487100654289191162680429,29856974738307892383682901658997870,146314007665,139865003122,310727143239329597863498868,146312696952,334985983202574757716887362800646362233,281811264772426257750606996552715342971,142013273212,27304225998921011303549,3644632100508856551023087981694,1287211731688800043706501192404475069912759643485246592,3288099320137791868688260273281,3288099321908733349556975441026,1484759985806680735895459857299617038740705919328588932,3723878398533872701730916635783,2991094064391856910206391096457,3268289863133344097525284803722,47868906886961167018766050741913423851651367802001,232140322929415510847558802,37929982867170267763863,304676610768885474111001752,297767842709465202789834277438361703584,225985960004859882678661500509356692641,34401264525765547754731697400452260,26936109646286007343011323707790503,43162096766047774152942870219265192,751328401830199965595201289394025873053751355124290729,2341300877964058310528334680080217579885738,43242750948432238402841872903017644,180786690857339584946068513693184038061,40242836255903469238386607994999984,29858083935000943687662457752917170,271180037251692689122488069898568996021,30830530399284353119650688324736182,41216362200273177273388948142855353,281816538773338266188432059822844941498,265862476172014914599720371986606068926,297767842154862020708585894520412968131,1644360053834124907879560590187592115754183,265862395022569459364472591800288679112,265862475835286759219624245176182510794,32454242362093741088905258800256205,265862476172013705378752852179152278734,38944454997077333360948870497735889,2003742094175831478059071972453712238384341,8378060198302467063055217406730573033199519916369052170000119136251348941066400342035634544973018,4912455596463784758257670165724,2341300878207387803441047987334787848639712,36348583891762914624395108503524579,297766625527204496884829701561064101092,1022703971083973888449584828700562937855784733292057801295620361698437622575593703887575717094,2504627776457083889428273678758212391048426,180786691213871151963536491380830639339,289791500822561956476607493682885170412,38944762046103104066176506045404398,149533594863,337644439194159096572332202881644893424,34887794776707811614253449079100660,244597423595537402833829644264231376117,4952060006904763897976056321270,41657524977320113908159717963498964063937754141946,42594189297145527381072347183256828,1436882652777240755006518861403308739207581226020246783,4912455596463820795857493038336,29856974723800339286011030179058947,4127983483030738798621253298484022505430158989546571049459353331722086156445422852,44542568424457712653901311507502342,200727545010123037155373195676716569863,38944613459447729001544549563110666,23447356888771741744569669006988557,41945152189828673927506035142104334,27099339509208760423651869536490768,372204367044940739490769006057225262355,566724052840112661798695573385947051093143908959630135672874196451234916024828907958429860066266461771030,4555904682500627811459051951383,3268289863133308068728265839896,34400779250852148744550678072136986,4068697933341232906564384954159574296609284757397763080671151048710034634069775644,30830530399284353119650679734310174,38944613459448024221507322953864482,2911758290802529200292499756323,2373977959347879584934389398718513078211878,26611551472501694331934218119288103,4476666848432088471460024292649,29856974723799453788243500499113258,30506011848044368562144912618558765,24502874109260193320881697697502514,5031294213457524220588436395315,220668398984575424452448907742681634100,244597423595537402833757533893366814006,1101580559825538042718301262144090851154053824177018170,1022705463478775343136996951983686863645904433426746445222446555524210621051918064711655232831,265862475865002157194043504385235359043,38944454997077333451023074685097284,380176407275923842260080016913644009504578146004178245,180786690877146625427060612515202602310,8377990925152035235021336446011216292836364971452943707474339948338005441851845311315947976856906,1644360053834124834132871930343372253205835,180786690887057403723516010550748517708,134470283181828374355261384539073572209962262992205,34401264537855543892709526683784528,42837340469862738669863241236419927,43486615319706200879726026239841624,43812025250645402905723453286258012,4061287239630368194355804661416163938146842512204629086550754303233078945505351005,4090930014475121140384238833578388042557279628279033070944855444739104706693174622,44461359499843887198057040104985952,45110475893359959425771834543510883,45434994447018386152554990564087140,138791064933,138790016358,138791851367,138791982440,138792113513,41944676733798531495709248820712811,41944914447302065171209562179835244,139867362669,139865527663,42269195287456958222492404841289073,42269433000960491897992718200411506,145238496627,145239020916,145236661621,145237972342,145238758775,145238889848,145239807353,4009412383651727014507516609835126087788410525248955111882948765697983111694128506,4009412383652050538806044860132271755428577559074422113861077305597533863426659707,43893452030941640426186517068977532,146312369536,146312435073,140939400579,42593713841115384949275560861865348,142014453125,42918232394773811676058716882441606,143086884231,143085049224,143085573514,143086753163,143086949772,143087015309,147384472974,147385390479,147386439056,147384997265,147385914770,147387487635,147387094421,148457952662,148461098391,148458739096,148459656601,148459918746,4098340708185985852592819126321798401019721873472167065065252190216060395257599387,44867007691916920606535985130706332,149531956637,149534315934,149533398432,149533660577,150607009186,150605698467,150605436324,150606222757,4157626257875491744649687470646246609840596105620975033853454473228111917633246632,4157626257875815268948215720943392277480763139446442035831583013127662669365777833,42269848960903835281478738002482602,42594367514562262008261894023058859,43243404621879115461828206064211372,127616597381139409817474135336864093613,42837994143311386508185462827783598,41865151564820039224544776565167535,43163225779453746131677400647472560,42270799756893072633023721590887857,151547569558994949788781544544769545650,41946301012693421259463800241984947,44217594224227918884573400583509428,44542112777886345611356556604085685,45515668438861625791706024665814454,167498630502384936122017563281205630391,45191169694661974454170502289364408,44461220852975272587126889360790969,44217831937731452542039522345358778,43812342201985809133755960339600827,44217990394058842542234905365321148,45516064608692549449367529447626173,156864482255270293048355539223127791038,45435014256477161523720047385777599,40242836246231619887554211526120896,26936753373896771997326899487872449,37159692081219635016118158491751874,28291976046103176733013186199760955642955823419141414760840273275303107435091912299971,36672854840490146402280107889759684,30830976061325863755319075576124869,29857420399139886651724736125900230,3644646609242095408873055229383,32291636424574613711617968346076616,3089975717721452691906410321353,2852329916837526664636671989194,30830500683885788332523516058834379,3723878398533908730527935632844,3723878398533872701730916668877,3723869935610413541557664486862,3763492480381300689683561190863,3723878398533908756920510715344,3644650234838872628229737813457,2674044787859293618926168249810,216680227991626147812073671582868936147,4753961791930654664802058638804,4753999269073784576075503769045,4912455596463784758257938601430,29856974740725743914825768683083223,3941850147122770305940413683160,3307908780684068547398021354969,3307889435804919377075756275162,3307908778618033211142551573979,4991683760158784831759117456860,4991683760158820860556136420829,3248480404358026903089242707422,3248480404358026903088705836511,41216362200272439403626001102968288,5031297842006212819711761978849,4991675297235325671585865274850,4991683760158820886948710454755,4991683760158820886944415487460,4575694797429831507103957063141,3288099321908733349558586054118,3288099321908679299764377228775,4555885338949590164649665762792,4555904681762703998716461061609,4555904683533645479585176229354,215350837716757361802056450171237144043,4753999269073820613670764811756,4753999269073820613670763238893,4575714142308998702819847902702,4753999269073820613668615755247,4912455596463820795851050587632,4892646137688395506226247964145,4833217762395335503453115127282,4892646137836059539611008308723,4734189810298395324043813131764,3090043418600422826861503714805,3644650234838908665829293299190,3644650234838908665829292250615,3307908780684086572791647114744,3307908780684086572792722691577,4555904683533591429792578016762,4555904683533645479586786842107,4555904683533645479586788677116,3248480404358026903089244673533,3248461060364195340917863093758,3248480403177309174984658392575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2318971145851420583904374821789274190163961971946402779519154313908433170521779477460015758585403855609305782040638577925623018595317429379758920620481729280741823617391712155902148770326713932920020650211107505920578421394217475985121538158066961353311090453500510396852359371683783332647715152338171980666990612147092018853319109179361935030449051165701261836606283640207643868936725503974241834303175616177199247206485441953899317480711996605464839674103611344898644606116701205941136181830646909131323510298074655707401121338884711639224767002629762541989294749268418262048393216893148364225114065766105178926902317091559650922392820215399791400042906315522552659097751632187348716337114983293905925475161829609209134618780940266180302765732773469938994568485277315930996325088533776537867317082371727519689626001094468143442109449578952686672363615487220948937914871043399408029886381972796079969416951668991737542718512480045376072759958646678971707524813188004468119878800423338607949702504243464037688753508670545723096766425806577343779820210310204065055413982062714237912878930392662149391208454924423390118506894645649195456119960961454547867107404118225480659733196770775275984423157683703145934436161715593800333667106826699371357749705232216068523528490342681855449795223901383355756890342813030677411642950111777464922827981904464190370501723555082347036111113822004074150097494681717579434740866142039089200785877457735268580393153288060472047316142654325115414536847525838123548177841580360045832231970526816469567240283154809063330129340656971318796910784509170964917060932399232194402536044148436205836820574276266776566480007894114491052730433482017546007096285930633893785273677395531108689551725090494613313932297046101642488562697834301184174475796141126958619390942377926929875581931250921450167851970424399802216594520566731729806971828744719756028077206832500990359477929140182033008603787952750573167232541392291890595579369269713897449355749805174934287933399929008016017617909604444152770248843156409633902013526327413059126455865594844531611771828812010390229161549314629620078008961764691769868999119029004104070637620043679182581822031398726744739801115972190295304902817462544974748797505225143817654238325995852789941829132310865446531008164271708743612702303074758836748675146724039404940307091284830589061299048065505176640801905064423521248219029047626490383710225036007042655970139081820115675452604493340118064945261353385480069624472809071333936427037090054711095620382184839710005202645194812564308336191183915947931523296830017396967105101691838878635752471187281912180683715020288836507863161137582267658171392014243938197146199394068948713647425629700848972070252605515950404069257851684275297925417717459798309242699900989350588273279998457746115196053062562110040518105867573747240362504367865900201080181797055147223700584552602341107527474046279941582049602955415423316703422436090640774335124102422423899721077777833049738391906051321777545566260440102746761248780099517618101786162380090160601931992537247169108712406363970655938210436521256955942228543982097511894006706021785462467437024622315803471581309979887711969636079107413608576212249759139715784971469608308840604802045642032722130361886426347164746170642373924223187486416526019622934283117752997108796788749914631792105813647996318588213155392918256978808126316683382096590863931796475405720028632568203090042139971830073130902486804112683522498510859616679250657927927509635718998861057334100627310610030793365752470483690304785036780465073179428449568504208320282159806170336111326097191914829337652639309655441459474278801683143803299440726746241400600316297798074573623841315221871693583415547006350684167442650188146450995433263195631319713034330616203280146968767971968796919179407923011689041262064792647095544741011593070097667759918662205246326541070449426550664274624055493633684342335999060062879684738194228455692436542678032481117582319572281922297181153467392563586597291841145432346005327744458652136673099986678335578606794647033136176204831044277291083386641003864608914794603865161793380299495050444985900993869)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3248480404357900795702069696000,4496476307207441694694159095297,4476647504438383016675817690626,3644649025913053013600563107332,297767842709465202789816258641805710853,281816538773338265745710202053815703046,305740695368295163999969028906449016327,29856964829951874714095794441852424,3307929330356966659838521579017,41216391921713714539212265485669898,4753981135186490356633856153099,26936277996459205673996728802874892,4753981135186526394226968139277,3723877190198438993646546851342,40891843652658051479112226904380943,40891873368057206489992163032307216,1022705463600288498775190156253704912629437998277634082285671814641913416435149189820854834707,1022703970355473051150065484132228551371626583429314395636900471119750263438724529204884870676,16414829489969283978913743081716961672618579477,181245115454917082018488752111769658049384592709142,175400714450346771851381695739424308123924785665559,265862475865004575045682733644121642521,26611551472501989533895802172479002,35374939035030261663501614721930781,29856964820279139505146324918507040,38944771949623418457329287430149665,2308633109533045621389528261846635585476130,285803330275256584802972368094839117349,1341088527779806512478786399002533896846022052727232042,297762730888598233683335595109912679979,29856974740727514964384231824332334,252563705030931376126233574522846287408,18057492944369093040353259942485267928641268040412917343735624023950627644581915004997471617422900,33270065067051976342535731166626743708711919914916988661845154800723233458880781751862,36347989616469660892570702428739127,265862395022569459069324686621476656697,265862395022569459364706811967606887994,157130338340923956260304210153492876997173915686460,29856974740725743986936147869996606,30830530399283615249872336041449024,265863855375867962913309200399693518401,37321812696675042628810070742701635,372203474579307724337596985681841821253,38944762012251852933385782236812872,29856974733472188510733840984479306,29856974733472188510733840178255436,38944762046103104066194100110497357,353584951541336113086410922290035365455,297767842154855974898752072271423084113,38944762012252443301271329315493458,2308601204166914234778217746422488242591315,26611719851690145441419647567271508,26611719851689850257485671195481685,8377990924157388762200858094197149382204872247196130371376676541847917585477554037222792566806103,4282233127266247505557624567462076108838868569,40242836246231324721562065900443228,2341268975356205881830385713793776831862365,4061289051753226071194249808810132119335031172887890978239428743571067611972376159,4575694797429831498292829460064,566724052573114282308581813064857106207333380243054718590873684138260753980972618050436016675286569719395,10986125390056506204159271931894597133396866912175551682152,3644650234838800511252675729004,10544838505996790878585371873455051089480949450164382471791,281815159004980933183323050757386933872,26936109645077081523396694264649329,26611383109028836191610010159289972,4157626257875491744649687470646246609840634219904931818723267150400237341259339382,22068687921332918247471179847046775,265862475865002155865607695309296113272,3288099320875715681430851163769,37322139533397595678552304642299516,281816538684205374434173162794622654078,37159860451945310204367207345002112,1377018815630430556330556092219878704823060078260229761,4098340708185985852592819126321798401019759987756123849935064867388185818883692163,4090930014475161611569428995618855144551590596917927540207930541122690761652180615,2308629786381926529147720057935600102413960,38944732330706457938591391767598729,372204042546194121397460360335843202699,41964343434077515671583358318487119015909215471751606002810431728223852172,32453905642403350847595833979311757,372203474559489802933572223882201470607,285800814810803691075644055784470812306,29856974740725743986881163159967381,5031294214637899650934769096343,1644359384108484352579628945579573525255832,1644360053834124851057981014944960557258393,40891873368057206490011954241607324,7405832655303098032860191660972618321080153553078332102301,353595011675925481313622101479824365214,285803329839493228493781202322612229791,29856826164950110498593756398720672,16414829489969283978913743081716961676645406372,16414992826172372786782687032019830715854657192,3248592836820578435619356939945,297767842749079284194486322639906281131,297767842749079285079930038177964758701,30506011845625926573037906215737007,2439314162932590049890596039126923661973170,10986197228342924286786952164920946239588656634132868372148,41216391921713714629284258033079989,41216391921714895220887385137387191,297767842154860811782766282090261518009,2853011777545171869053897302618575758235322,163707095806940261822744489964713272613484205708990,40242836246231619437187652528805568,34401432955729326045929113350575810,2308629781919647840567095672794138992187075,337644682622688423272516633379289798340,180786690877146625427060645501893613253,3248480404210543035688134416072,180786690857339584945564070951157765833,297767842709465202494686367860962367179,22068687851214777970012093631698636,5716005690453829319751669583890992020991286702870328944601574228399822,3248480403915305045320213468880,40242836246230734317731287641003730,348928272010818129802198241841128773332,38944762012251852897356984680978133,40891873363220765053538114991789783,341258444614200919313745958197302217302307576102360793,7405832655303098032860191580090586048660726147649689097946,40242836246231324307301269463537371,5546278478431076291372985554652,3049094187148236516265884678856758157973213,30830520495764334128664042811561695,40891843652659379770786331343197920,40242806545342526317200218160273122,40242836260739172444787531461334755,26611393006504373730557868005103332,40891873363220617767842298336122599,11330096293040006539402480719477573655202961128,38944762012252443247225932884711145,3248480404358008888690196354795,88431287059663199562113333663126607758584455468780,319035490404372015524014714357975717613,5476929649892202222477537253103,8377990931120703362704730290080811172672697398815773459019438127967001040697115178298487786968818,36348613544293647046386061483710197,5358087406120805716087221327606,496667228191068470039597772724557409254063080980410632945701405287307283797752,446096283949101959950210811,2991152096374000095274051376892,4446986516095056019600655914751,26611551472501694385977413647636225,11683460271360928952060639893886724,4009548080377846353862243977572858921371517468507337867580362690875309567952295686,4068697933341232906564384954159574296609322871681719865540963725882160057695868680,4009412383651727014507516609835126087788448639532911896752761442870108535320221450,2337505251030925999026462627597,26449272401930184010181749831210766,37484250253796350409202511431046927,446104400660633770826766098,343615741612568149783125404800753407764,4061287239630368202583327497074028097172649309147436126557229267475955625330218774,180791640716103037802978328794078910232,40242836255903469112283620210808602,337644682622696886934710375181049501468,3644641772358171363418626856734,297767842154864437379381268491500787487,2308629782487614741473922008970908514129697,285803329829580036330057194135986018083,297762730957922875883280852911151650597,29856826164950110480566163481204523,40891873363220765341772897511544620,7405832655303098032862185503273322958962461807224272721711,204715715923878005484186006542571312944,200727545634048443732645679314963470130,29856964834787577434037588602558259,29856964829951874155576872342689591,297767842154853557047076794422966359864,180786690857339584946068513695331817281,281811264772427466086040704641112741699,949720403752561999579436980494056660337515135205256082117996331824865698626966379461355666463245825480520,10794834846150292915268020629002363708123715403,19914371984280752450276400072592597764486571597561891083544396689228626163215282313039,30506011845625926320801133582128977,904032306555553959089378854991524403604803207920097110,1644360053834293268931615558167771929417560,40242836246231324793745005069440857,329668746621658110463587248389175547739,297767842154853557047076814216054708061,2308629782974481707271758689410057663420254,3723877189608053087101741963104,372203474579310141894088338353777874786,30830530399283615249872344632399715,29856964829951874786206165037913959,3763488853013491957046961411944,3723878398533908730527935534956,27098388727737259745465289083918190,3644650234838872628229469378416,289791500624483086086589599843102627698,353584951580955029456525739244800513908,252563705030939839788697532302248220533,22124778546456907211651537655579851570307045243,289792230989307687936742755783931467644,12163153803728328577565910284213938512085850501961129138047,271180037271499730046202059476307810176,40242836246231619959664587495085953,37321961263987309521768161523144579,26611551472501694331934220267067268,3453610357190329191041648706025507280634255788469410981547884921139499473927673733,289786957275600183955413381805773592455,3288119872614595078127415236492,29856974740725743986867969826723725,350936555684355638941192705867319154575,27098557110553226165562959485933456,4991680133381109777697224824723,26936099727048771907200412662765461,29856974740725743986942745207379862,41216391921714895004714603023603607,354245183993957794326849152608494524315,180789044280397931634582743388680099741,24502874167286566609022247913330591,29856964829951874786153388748281760,297767599241321796603224905860534769572,180786690887050145888953636101090940838,4555904683533627465186666747816,507522736557066863360557552569121900615307142042814435824400553788049139701674,279024077849021697082368180515401603388481702466797430399770172175085417081965039041386412,10986197228343682724466546440596937436988037650616274917295,2341309521597240974910751932697014208763824,4061287239630368205875943745920128402591903506222897774364798704935505784363816882,30830520495764333570149508827223988,30506011840789780536692823468316597,2285765245739059746228235379109283608221218660975258911581623614013850449504057122042609407928,2308629782568744379888528690664498496018362,353583896776796470836774495817057769404,8444846463801155415157907804313820890762320079928529022417296176875218163595034493102989048551357,281816538684202956582497904731738085310,227315350279731086245170045999448266688,34401432877147376757435356195067842,354245183993957793293813470082250151876,455767690506018993347860423,4912455596463262281318677256136,5810281573614470658072710941842079419570464855314039400118910773893068,167502038204720104756529083238304880590,384493641742418405723013380997390998521205124473931574627697654686575853049808,40891873363220765539929073771059153,36348583901434320983144962203850707,337644682622688420911333418336500750292,4157626257875882668814883597542878945018480688523126128692639364558865428391401429,297767842154862019085020181464122136535,271180037271499730046202059476307810266,271180037271510610378578591138880165851,35537218124944732582975341588060124,204715715923878001794891252588375316445,297762730938118252958780025388350314464,29857420400348812579478538015905761,6686856692378442323429352191944153161920872025878539793498615704393702,40242836246231324739686423089125351,22068687851210498055109441380161512,30506011845625926320768148233295849,3723874771756359746468746926059,1484768762309598666152902183735459308652859624858589167,157130338172143902267518732275659071711016882804721,40891873363220765341790489160718322,40891873363218994328232227411498995,91719264188663427228631539353944268065894226204664,297766625527204496884829701559185053689,297767842154864438560044946779058640891,297767842154857183381579382230445627388,981873342138933371907235151074264588857644951395211262,289791500822568000662839593871653607423]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 372215936755321595756654054785453859471962112471949479210835052859073031344919353208753301442581431399743499897288702157445319799371841088914977802735221494412198889298065017027792197535703099528181340812941561239657285192885400916811326937873541590447104645846780264568362354581485079888754855020426683329374033999340633201168347581753933131907423061606074239702679822630846954879799497585388201032362551892135854154172245672282285308014008452831873500526658859173038301026821835055274507585539106884762863952728770346960879218094518115190307881346695471770420615701725959325207463464755422697824397169084882840099747139601713007068328883677051252508795605254190040398463429417863576423187116778954891798012867952771072523047373610672564576928180795453824101601227197509036123948768461707024904970950680478669305872248205193579949696113627400692429813330847117574802826818049598039401521332671242159438163379987399441834169166656104189111573097451285043533521727668086295665236172343382276966258060078400770559582844354123994332218509178375288224587295224465976369213863394404310237343620868202941430590215951277497180310496055644252277361525844135313942932324318909749862695429203977478221616806752282945795683751819748154307026241575372727247940271193571010295981702831953281645988895602379420203652076049596853535540337151692270166574884965649892639046862086076497665369306559765214661940489042324948681737066449411103656994722538957677684884688524958688255653578008095743992370252894217877236787942660960092697741557891085447514092259332156897566166598906257000881760557301487815121273416951306476020417883853224787849390489535783039624503425553424198441999252234806035546779866823041173154476921945321599242070027249693785849694521698797248737404991168789166744307482236354334356772318801963756248368078287492238466501622200329967213807102275784433341224113751857393649291407663542130071343323203150401086552798209553287769485713455091987566162230060062421671958540373286532311985509708747616133454033290107107290249898855076975995387700274222857680974438166716616287270405629747896541012759632934360816782851159186761152125404543476494745523771806255097647241619574223061695143288695179339280721714214951907739512637927280311891121619189353809507356616781355044194352148095013221869504103089619368985732060505616374778212295878030042392394341446353016087788487459572604959698156431115458568348216961435232987567899699601315825571966584122836964259272680451103373040029844598798104108993615217787679026917523568148112821463621114255227598312803380939507990976683078101376502118233152745912726801504752274317042191226849156634403522484497885750966262676191367379424972171271202756677776245038752183656036852125187549634977402623278459095353274240309973246079141744276823423126047492618365513604687083975160275330723665760970485833749177048317611859312286875891016845954940717994186177316769691412421811553199402064974849312630077866078504792831399249436480798237763749010225291552506455864314723198960182138032136613927753432302835615995224122572271309603833173647034758503924284317714128342216894697592645245356378551738183753860241658131338721296353437427093755611573598383484733118228634425215909826154536481711658246429946065844590797302908895751980579541260759186882326969390264561623218468726328293006057025723490120312107345158141652948461427589443554876786085201259051018980426670761321234776820057449316788417600246284602874248267121693342339466629250754174468025969866861846325508802171230068847642615154700143241908628977715371772654825804225611310984686331163282089809735532409858027708294577277898202047767837723941819605073253042259746089537437743917450726363254162662995075009717846734285068478998775111286263056191257721198201614730958509076673622919600577146183437749875415361676518070265128549294828691570343792756353911666150933098757523244597354530503555877819405049417802932426940278205079076996297208467361461906711294640914)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [124841793256283331439216978043484930587356760672523729936145077040985139579922427881461760,30506011848043778176238367545792518,1022703971083973894782848267204998327398466863440652519259384168509643828807106721155898415113,40891873363218994328232227413596178,4991683760158820860555331115028,281812643986184034713948628240204830745,2308629781919647840565619933301245562066970,281815158975264327168581900466495166503,29856974723800044570442618959861800,4912455596463658604682418624555,289792230989302851790598324310127548460,1287211729547928504647561370817046115738516938911127598,281811021314183953288591506789509634095,2221512846854096914723077707801737365821489,34401264523347253393620483181910067,281815158975264327168581929058360891445,40242836246231324739686415571916855,13732644744760477662861209559583293774399115210816079599672,119857585710319015125355296985217002404918193133625,271180036964461581656322212317681588282,271180767418438420582623331999615293499,1022712426975604820747715539847288258878963564812637384923847149025596585738352217167391627327,271180036964489387983389212711083317312,10691910169163352806344408622477431478374183553507003209796,38944762012251852807282781030684741,34888101777375073651259213396514886,265862394705648344612942549387177367626,8378060198302467063055217406730573033199519925351075946911166966603413645767538877468850936617035,265862475835275876673440246468148992077,33103002145452433817909320525551695,271180036974392908297564157524103141456,4912451970867007552095396337746,34401432877147376757435330424248403,91719264188650134461697738521976917740179533764692,4753999269073820598275452966998,30506011848043777960030401059362903,324351753498975302830003808327808686168,3248491284690277327364642052186,38944762046103104066176495039060060,32845106246877266837914260215744344503113526806348621410309747567918939891621319415901,343615741572949244039632369337932781666,297766625527204496884775658363656607847,297767274722806825130981431734324697192,297767842749079284046912370050229868650,271180037271470711399096540311254210668,200727545178482882498184913062997465197,271182714648602611815201425556213864558,24309178997251255822705718412284461816783935601,22068687892318255800852101250422899,4753995645838190642141626112118,265862476172035466043487901105787508862,4536115777825355249546074101887,54455112777958980425856,37159692092101738334143883918809218,1426203646406363384273394833539,32291636405231357677767748917237893,23853123972658047144816119916894342,203386325559850936588295129537867520135,36835133924361464071286379633547400,36835133924360283479665662222243977,36672844918835944825018471076173962,36672854840491326993900825301063819,37321862227575093261714969347922062,3644649025912980896623501023375,3644649027684030461684249827472,44867007691916920606535989697026194,36347989618887069755918813199603859,3644649027684030448490648082580,36348613544293647046421249882331285,36348583891762914606380709994043542,36672854840491326993900826643241111,5159836853209985630387390552216,41216362206318249093302270859581593,32453915507237153225034192329906330,5268813058533514346204580944027,5110356733504985671017493043356,5199430377267353556949168986269,32453905642403350847595833983244446,5546266388730122256313482352799,5229169955971864506967905409184,5427395123654208079483262867617,5397655544949697129464526444706,5556111869978225804651614345379,297767842154855974751142090884727707812,5159874335076400882013458012325,5120262671966055852052971722918,5516500206867916803487610149031,5437269626206829298261298419880,5397684562711358952885683886249,5278658539781617894542712936618,4991680133381109799695511460011,34400779244806634040597222914267308,297767842154864436936659410722471549101,29856974740725743968868964479965358,29856964829951874786153388479781039,29856974740725743986867969558223024,281816538684205374286563181407927277745,265862475855098636879760462186579237042,265863855375866753692341680591165986995,20446610168748161147707222080231604,15577564092362419610404890259658933,15578039514540277747539672810264758,163707095676245912167810699408232620657322509998263,180786690887050145741343654714395564216,204715715923878000761675388690687989945,180786690877146625427060645501893744826,1341088528850454624851922841979053470536624866415876284,1022703971084070234705167271738380270101647631691378596071708269067607962476873842132977457341,1341088528850547207576482719795803471126791082954987710,88431287059663199561875624992787363496953995434175,34059274326232235783613251323700282444864673765052887995240459902133941904850166225088,1484759985806680734566151157740958848232116842340292801,204621648525601571337586618223614160771671452457154,2249015047982879778656668668327566908533088714171697101785362750487929317859496348124779387075,2204283806685680302777497551572908481779159925228621461556178320558228855940250436951294089412,1287211731689061386545984753071077159515751818330380485,1341079759528382104999911124495221279551628607582902470,41657524977319448158416254658033963592196535982279,279013575154498205014604081957425976564885774737675005163373403068994020684054777285581000,21411220025677096173264367155691443862783793353,904032306555553959089378864863612351303845885512194250,904032306555553959086863776766251526758219632680900812,5729401733613018738688709896581020527549553422046417682675599943145678,55635704398676391729359,26773830569670458164952863059581137,43893452080509369971880380652951762,124841793241461944016827018472509821984244469511451277031895894600792323078449667530561747,110355506171332270396682402819027104447519955097812,2430953611362396539340380868236401094297677196968004233141626540062892783187368149,4753999269073820613670762748119,26611363294734209913816903898601690,37159692092102476203906832300873947,2901980535530763554595362145580479464708316,38944762041267400859782167568881886,269077613120804248031849097478218333008445414838909318740778702605156033658392503630698719,21905774932368840270103697900542179,244588337076039802588686061849445570788,297767842471780716280275107762575251685,26936159162678652884555691091957991,33103021952493062383989320865028329,26611551472500956498200064340236522,265865153430275555696502343447651555564,244588255886965757657746647278043044077,20562512217851499945552000569268040132761917683,4009412383651727014507516609850094422271828951432107210385626586118535449771514100,5031294213900246060768500816118,271180036964489387983281088936362645751,37402674907395443577681513712720122,44542201954304300019425623144569083,122050105807928846778535973530233553192811432614156,15386816557235698170074836531812018093578931434631223264649907121633619459921846533153158829545972,306406607499823375757616355277218814458,50911352402485736422530228582182296729669783662102096372557882740280171007]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7597291997786386298642079035420083109855032659507305716193713450128234134859500363837945984285540593220747808177059194787565938092536839086133052625090707837046686644959586569593113522987685106390873889394811221896807253127177535119689913448666569548614395750345226050682983546348427506679665048558559408193880005604412708422947206804701461749165148063347186579207383757922187419656140936878206095728618331238052505812212597373491759210576128302336320803791525031396391515634970473769020332377467161339762929786570841124002972356230223458536414303120822391455327425082329274401263430956285705059584224438877268460614244990635777250343601093123027568501920322698709693534163796735154595720126577965931191982771209869500498045383346251259086826134905628221613260115335900339764386679238354321423101444047541638996017925868480200751841439664860874343575406796808651619226538462333030554004632452135517522436345667762006246186558491152351475696061225085581980635719704807743484403546913478096104406927636578444490454844689826638318808965948739083796208111530629212199572291373669967241403373190712716374058542850284724123791596590742575204714247948535904315426524861031485704689413378464788382777943546263320257390826905386035831272083719350474782711778781146681345453172377090367528381258098399614638131274477446846020377598419039899337969170899697299418927933703344601636247180153284564695758848528388929572290116030549714776382031293777601748778962394297370401674098550749552266977437655857786994393621493771723159850202656098505188162086982688819337990658611466427298698234724794761971422978210166866563376764943600586401678269913566490696249682832193003124709365352512682640020138175805036951296068967856690652755750619823438031437574552784513788397896063928491387852225971553096338459526066554636470597511247331274007586558126714384378486004849562008528804519458345114537836341851106801844498054573420431202269660182434214863311731486060657309240843100007168181268425168050581720806596191385841393685864571403303172512988687180314789869938089034590706889893234216250656299010384294880944111121671253125978329666468920946535985418947191061799202718533645004260206085255451826360080676845080610550178622299961148575903137171952428853454516959612824070615362619885195478063305194553443078038643606834024971888899499063414300825240420684313491623662336471640741727663486233574397435126881313199263057280215815873443386826386807491060429395333565157739512693213793577294756496014153660460075019444062128308438835617749144716072238979937212049721962009642760154277072171329252601856117099777136768856244816110630742205108823587329249541922624955456624238013962074944304588224430996072909303997860805526550224235827914349964796435942863568553116744995676839648797337659070536525867688428218436440102511370557195672124507439777713772943425255458345887463281445506117871056428270605956728017102977565311102890417631569392084605630876714634011886896961394329638534683415948396669152924948493947519651964758121039856311260421827330254881163112256309030062477689246422487336742204814569811682890926271964069435117815634766919506544436074189478070059804888322592639876884662484844100144527568624146947286422744324349631583578390267236953365805807389705946733776972447202462732858740904370263936426652181345113300675990548980966974740861186418074829150660792207876869018568076319576558512572265581970177540615331373525702115967727526899274062860330410308826455392537877047839102385874688542126626199634)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38944613459447138651717396495079940,281815159450642974103518793608595774262,26611551490636024402067829469485917,23775104373499049092356833955637138375816878948,2285823443060414199377031206139410786504652220301240607669505953549989648639464708596785486726,2439314162932649479474962384595137332681634,40242836246231324613532849448197064,244591987919674398055284646012853328841,244591987919674398055284643804702350282,68036132300060058098636,751370059176798528763287644491657109866878393011051469,41948588736767976602444545603509199,271180036964461581656322210144965106641,194750936535881156862761511874672274102826211318741,30506011848043777960028198278011862,1878273505521935811775609029602904583559716791510918436094192765958839563489910920737766611927,2308595886605814757216916190020372488526808,38944762046105465411571717782903770,23059569502703561583224357057891538744301951973,6848247753448507633752800306293046323415559167092407215972166332226534,6155175628444585736297622890202019331425660090687956622311,1211813463683146941646261969319742419907793530186194513702857502919640211131378276210863384475386457627626,1211813463683146941646261969319743413759267468027379904307701670811305364091070268746527327878874684726251,6214680773621730254992716168147381190834647030762482366753241495247856,1236461592267714781626085516825184789096399115572386964662097780273151610644575098116231781825799683054577,50910664897509214322472094547784003873639035770099822742372581399170653177,751364210850753910495373434402641923835337911760755707,44174560463046645747324082171035703115570220089998767601821134626123947004,40891873368057206489985558176898045,417060166934824409863309392974745382824499330933999227639938199964496528940031]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3686827519480849929821583625876681235443873690862572907805020797045826147874878335879359444542743752465970627353819755791022649863644817503996346622821141101538364767358072761933457746846014007106888300856604208876494703453705070239580930804023262926245608341032961796634648699387520276434236095778935333419531484495104719833868576066153117492823577647745550211344575071322219195329462028872488235652376944338742521531221248889821749343704371461458905946942610986906483791726163755323364929500933656220353374091186354035975140834302022174970065334938135533960584522944967895561721337911144606916387706572532816440381283646692713109756266626762701964742658696271356139888408230160799688823746135290086335828432533055159335399322428330284543026673004103482892224323132022265347578624277853456485837435857650909099309037000664002643237794259943597270990127028054263719516554377644511723546644452449787583136131695815605866479942452120226342717947234551925414019086256969621332190469408270039177732233641519162190481083998273757368654846946914073990788310778082245289529761254658986710903072514186780925930872668448043569342926166013101437385361737912979200582801812284305279598597851393951260915477086258400088101497684685428415877436347354161798800259349261864312484501360741468903726797284527314854873383430116105459831320203121318771317311319639168962442979484258473961235488179761447842078994414940028185154896579439692696761680951432118197163794425137882512885156616135837534345037735879626016364470670705165733429923757283027022564063943113534313040923306757328123152123949314510552918364902308792607306868591779176156875007306819175121418482800636690848665531782818157810016421192078203152453188288870725498782661886017886355367351432361985291624673810212011889613760058349843510420297982990530976834807786592259181305385160599799718538412721589507752797723839482163602087427132881807381097418495602838712662493988201583743720408993477754708014013008938406025468362553305348886199416660414499853178429529373636420552585844661244094275724714054928216621495106376237163193886793007557121939432574437152787481005046689934916344882261577834428268999238385223994957434398004134857714083915835536816109531889955170324737222923911298261775758273374982451765402361861451277062696116318749746771858799410218889706262078732496964146714842807146173849895717062598198256540949580305669237104678923729749137558258193014974542279762485372943510944019678143436160291010452723756285246473055242579306906285265197635932686612604981010944156790611431295191791767784816067683517171851141559239613022653388016284320951064047398091380280333230369735853713625605303954010793102015447263094813378495383578254639924423610784401817080331723830955436755467461042093296434388655060939338519930683814166901872763331228246740910574505450257787658961342385217761324734836622409813075859046422738918384344452965600416)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [417060166840397130640393080231803526458406032328982531583757562374762609777674,40242806545342526425350395924061195,271179956122054274810954279288916679694,147926181205129657550691637878788222977810066722603949862986291007956397779899331524230617141185354769,6470808499706615053865293611656158146938936770331922246808282517117970,6470808500108398604790637624666150111976173625988734523393004059139091,751364212456614469762893419192352432022614384506739732,751364212991897688742077194774194638490801960146869269,751364212991647238260593836834278568791768590120819734,6155175632829358257232714336888554079134772050743390542871,757360023637464568587994266963529763747565132035038232,751364212991865021634852784681702154528488510398569497,751364212991843243563369844620040498553612877233036314,751364212456429353495534283655600389257087164412763163,751370059712103525813954360135160972309941601816714268,757360024172704231424212162422048658266001441344101405,6155175632829179981942214419091022570350428081238958316574,756982519566535922513192364253556302711546945739557392075751595039,6155205565844660203735959985633004639392368935073238916128,6155205565844124985851195250677607782153825374397095386145,37192959747954937601058,751364210850753910495048836620820982844217162196229155,751364210850753913154478463079790523096518344362597412,6201200802498724723645316986988269894318150382143269250371682859129893,6201200802498724723647509507053208631062933607820962946681504829709350,751368597853654271734546186185756763664548161788484647,36672844918835354475021980060261416,36672854840489556052283616873847849,835967140690069836944194419271138235403033017882355801455001508906,3557549136911645101189753553940735077671319993532606981903467827665745759524265003,5392402403488541666776814859397475434398346496709472344724072225578028,92405092720524039183579560135488466135714479388737286666886190,6201200802498724702695422034277384395694907846000329576894055893605423,124841793167345054917942474641318541870454961509082794568675878692414806000894668002565168,5392402400274224225530837541918583817941299439730042161687876687273009,756982921938580098037469549098081008451829998734300978788653505586,789893013085076060820651987397786842701672949349335440717296081971,835967743340882277683962698352742930500893663479526632611886046260,835967140690069830001526451287173992655210282311436491954635316277,4090930014475161580304239559538080043035297768322462894872891801128269319113022518,5392402400274224225530837541918583817941210303204574306014860621126711,816221688603958011932357110475899604675677426623107782976053091384,6686488073043624051708802951203243142655191805611222971164211189029945,3383861691405317711300194633106605738130725941115296411462372873903162,30039783944812540585014695166608759106967517577251374943686935193325935675,738882371808118673513491130815331918911978294145538513953260739644,6201200802297857468115135945617915354826519697862870298942270785100861,6201200802498724723647143864034933522965904988184164604146252774808638,6470808500108398604788443454139166363597221296132761843569806124948543,4039055159711632225811730824777015770925243908863636595394165698814205330225273920,44174560463046444880068549797251260370309164311640465434392759527116545089,102046770103766462917952642106974266720370201940814546561571907,6470800270174567387285253642755624595252519802075253943108562415164484,6470808500108398652682219402768058846072022148373151994424240062766150,6214680773621730254992716168147381190834647030762482366753241495248011,40242766921589124758391021220961420,42594327971820173748910929312259214,229281433779533180148389774121448313422812241092486086256409778825212692702264669975452815,2221528798401352623796457001004328005934224,789893013085076060820964197830565703438957384644116309661799849105,789893615735888501560420266479391537799533594946506271874180619410,1236461592267714781626085553888607761467949517315119253886128736037201059271965341509421950382319447841939,13070501855125118072162698931400227525673143473902230543508,297767842471780714951839303084682517653,2052702877929124645903210152585007542148250,281815159004974887521045105129060310172,273045696265695053822042344606998866214264987639403410169308021912850556787536999449107614,281811021304280432974074240026029595849,36347989610424589054654002088647882,15387285077003681827623542942275490654499532259207340869690769199635678805163247341693310486027763,50910664909036182820101378046980765747003614345715306889807908729882156532,30506011848043777960030401059266037,15387285077003681827623542942275490654499532220294859597338613754858701583468104884733553141718518,30830500683885788332490530710003191,126054475559487661457206096222302670215454541134526818978412673054033349757301827966239590039444528639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 496024784653126629827891534304321113873334212130161240583499663092402121170462474721177968217225660527705645937348800923787933823356735622688761588252520007512926694013585720226365565351428889057864200900761608648908189522344918050542212832786870731097659693132572058848083395123390793215806861617653663965011686797689439845112030959665037512587468042017903373111529228638488416972397571260942181524536128442417430576678452013477314149490892411526137987764734580211870820864899503258037925795897647432638381436921318620787880436767176372037046021798275125615231129909970802746862989569007551596660829480650398816787574242424829337971011153519021522163456481415609577335986631636152565027365669475470028960786889533921777512223863583604875197691295991362389975391791359912974716696488613611132740625005484520451731136123984613775546866660029611674615602798254232974271319942765168915005456654716043633110028135139299734494855197424836566957262143870396819157484135496165564522729240168168522033344089013281050230404828882459527933383438627796322219884672292495148961807278898610377963523009565907930589047866462973860575082729694196386016825450557016329259157096559761500749060056289200957977588579028024629263220516617636008381370612221371639593293695038383879931222765602488236351810171488112001459528673501151873642575478582251996543929771146163051959046729293279780443591673897021850730685833093454725880169144571420911912610955624931851703689877544813136126498884221698895825054915993867651282591873738352176852526382909277608576354364285035097173380418300025543609719014794641682634858309316465850731108849716727621199405926551537497823555699261089189943990087451604663865710246220718659650229952678486956435598936090083324418220464689067859150043604789509623860910416207771149915792242523204201790084976205091666888096865892865733331114263706326228763251921649225052467984645688207176031534873642115355336759113240306293876958427373428900170985735262441683708025319994365906888594261005495215459988446599849582419699594158658591197442164455218860314555183889551960429603513295277409903527516342323166461301722330243111182539277482017102587421197023058578474494764101271744082347036582220939391712378358688239822830838062993246926589222679716294980269088812383914155531515765737319442397810610916954218319370109368794968597157587045154818387024440375301533849679770310840558677232970131644814011139452988580729154117270662082815390834609240684237718379935302907801107260564170098218427219574114224309736445007736938708669508819597064574460927668702273499251972292275643963247366937817908910959171949187599404096519040759665167777965752465321074738152194428020904230612981640379442448209238980896845261881009616278129846710938960165127869567268236267159891568986978908783791129706001238445008553894621069771334585404966710242353686684757428360323380703879487211440083294123461984921600887963519220420049369389510104739984933849433311172330432548921781403795349028371896528652593699807348968217218798163457278976309473691429204661471511160124847491123229275776152572004698)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30830530399284353119635293014466270,4912451969686127687807693790944,297766625527204495851613866253631889123,29856905399157844156814854253354727,29856964829951874786137994779205365,353584464634741726735062828236680896248,38944762046103104012139896580644632,36348583872420101312393860131856310,40242806535669791468611287131791301,271180036964486970131641859677476364230,2439304196318859242107892850015081471156167,32454083870705731396463146419363790,102284828623,40242766921588977184368063338160080,221991379849652028748291764117576392657,102046770103768289794933971521173201141426129369962216980652011,297767842471780715985055144992405725164,26611551472500808888218682208198638,1030865046122211322512475293504058557535531765066062141529322478979019682074345253092162019311,366309541181893057318068210,69453588510943375259495464946949352673614887010873384008516714721992625085829657400837429878329548787,568963797382029457683414850010071957493606096970887338159879402529930789644280554154654025081425347321844,568963797382029457683414894479661978806024336282625471418318263866226931781459046745715858370438057009141,8478221253777267480319780225783004121032457608913123664768300807269474144123171629893800371003382,568963797382029457682989935659487600571760703990507826657490237370184276261185212781085473058049417650167,69453655358316969602005700486627660565783572737898850059480825289963203340639383806593727896477605880,568963797348654660247150674446762893132957748375691454858397435736322765435238448063184661651638381027321,568963797382029457683414887063540513434788632513602540940009915576325882649261046781080907613626832101370,591068275460016622355105271551342306495990456834023773308934816608674554533006271253164766236115711550098821173321723,38944762012252443301271327436414972,4559597732152700545579697946860052671864760792369737368595219662392103960049367929744572346329841283276776723278978981886,556591520038171453317834222028815023420991307662132720044826710196600539039597188375930519327203536380648785010860031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 47287291382388859367563192217290145229751172595468241842867830315324830366792226238204714197908504774022281169736321142914256400878854847330887526719879878709980545715089183644710137157381880491361190982982281058665207593663263932742745087907007205838780463930092663880326838946281727374356767057631220081314185335017360791240518293000737563338150524019371628064680151124436185096022935489700869866328184028359688937459994196088103347171411449544112189686210168413424775499035558378819139641657939722730340644047204254891003124808054115282394113429043941941164990067889697411178225469899297465728853923416287419903739459688644406219395892082472821372539991935748138056845497271757382796729687563629528254689634519419006253497715138667908500406298943900801388838833640821527547870848399897883869476749267916458144049272259024599362470903155343447307352789004960296063360034312004983666065155786527279625840528481839416433675735534044365279648477836336016683617860089045484280449753903479639223967337734690587242486420994764803002911063169520681172640620875071415943917397523662798656567668707788189629054465128776247394403066000775388406797350782031054153883713369654853306156449889052457231332170176258435042670099525922330967926590278336445320014013006459141884985326571538897765658629023396403944405042342743967900672152276870269371502976528241341579119175815287674026244684348477845481819711492328231825210830121797760759260022659972388202316005209408609963590269245012529702960266949780025563937468869678510048895656701440139921612841188497500164571547363091307972110815105521626697347156867836139321176567988439490555346588396560246693332020640342146401534047632718360319314908801407345728570691959818036691124772113630957915926967978199011809132444846038852655935306843052501269926627021560477612587254020158101346139027843574556640718975666698012682494789357550684746502558455224233511448510796708784481240882458892494627758556156991021430150311148247052251073190423885072543199185660515501354657320290837056656959353441124090135537518853503936168643377359178368460635111574792887831004133754166423031999685640271855878480991461923234200052761104744983342182598518491375431055929247754333985577477854908372990048295718436308734853688741739547943533686791721804803536104623510918301313313031861464134956437728140035456952639000491552342272885128187645467699520479293892213316124508685323443192523374371498442998794165497316630569124919393045122320816354350799621250705190121198297528255890134144579132873479455362360088022826754405071478467954327661126507981053943751340794978932032697700537824457497521028325072317520529784944700487747983142745602635243486893070200282264987959077689844598907584101385642456675664996616894602378883017350330656300875653580326575750325418850765865261977600869585860166215337092945368196816754794900598657958303004504794219959728293563663153767317054230035103550103820424303532983039601591289550443880386412)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6470808499706026557619765117225527926773433430499545847037110389219328,88431287059663199562053905286800548102070016778241,449626691938448258360994746868628736195528476837818644828874287474237280362500,40891873363220765215667701577129996,40242836246231324793692236832841741,90195552966540070894477472461494925805884392491322611514908688,1676351158447707021379429871965142916111817388424503313,19472896006714202263328637526122515,69453588510943375259495447756521075104624234996045807874566738334382035186308419890103381137522008085,6848247753448507561915244951119730834125142555472870924036842024509462,4068697935218993265989980300361866124398403172482385501104230032350202903255228440,5546274849882225553863759470619,279024077848999980874956742441154749810454537854856273089587982143019223598643171141361706,291120647708510662520489239448689254444,2308629782568823608051042648757317378777135,8478221253777267487731379225236056452811870891526092920252126932932131887912124564377627974017073,281815159430835933474880638420690149429,44715231907040337174582,4009412383652090978726045586091963755906595699117851937789113661986698475846508600,7346998533642964408627715832908007531321692180305116137311673561555001,3723877190198438969452727541832,281812644075325389539402783025867792458,10986197222862293321027284874193653306368366917101888479308,33757636863725348249924903767981898068847169353303632607310158097402866874714464624719,38944762041267400859782169448194221,29856964834787577560138378168934640,789893615686770821118070021451114653162233671443443166971486970107,7405832655303098032871490018054757833580408507662072029605,72151925796941501942749270321394474612992624648004790916412166989427605769655047713280007239814356135357733511596,4842282501109822129184031834979199517024104066853771163448494811720885795512014809631346978699193825798982966154943898032,754350424115853540368307289268573653685593649015169461,38944762012252443265240331392655798,72151925796941501508868739591103612218778255116193593363858291027183065258270887665363558905704626062043587387856,72151925796941501976144439114011255339966077430516558696824603491814070987815949542732057250286012360207158583772,324943386133169425940555753180728946841758968565596199902127209802002078259686849565678948814623291899285479733297070946048385531,11988294964886360685709263212793911016896228691064694638105112167763706305845264862218814913328054693543332602141646507935442203524607476510008386047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3594239981324762926600481842296886133272484105462935107084229297227371993501835782834764304323854227911016333421434393425105190630410062426765765546717850049164242261902794546253985907365763402165699064316042659524870291643238255067795401802189263209476512177787735098362798983602012993946714668132810194529378125994388825508526594797639267011315565923556161726780326377400965250633616437541767949016056523039977482167922628017926335001200317217325476936909825872152372952443514171724956024479841442349830491116213161229051476551842975730800027066603493269371508664066101077352213134999267367096731110956761535753837189457400030227381789260510738294216139953691242184163402250528045161597578741722401445398030788634304882981745534151704053554521106611450187207471601438335595645505709343749748552134726795301973185008715328216577954789771622420873755774975763865486961706311253625829262007471885430250200775398722464114659839333801903122057959719997530623513921450403331260226107548250114456237339527017408897354582688362014555781912540413765319828212270313286557100533103461923018735666044083028134395590628302765881365236079465309401264966162450903575362331378768104740037991247497180604191078708621105835835491438495329029610375270540643183012664197277906809249391141567513315540533111127124010634796100121606678297873047869460208462279624001662558113614435668888855307108203557977191071709703833231033925848058301380573095402446310990707256340189219712073564620389398959304140917328082446511275539910541059896462289412492020094867800389633723117708692993914292103452420743223856642051046878448388266300157026432543073652634162005323406004212724619114745780678842928575237223005141290889567585291385986349695794094764371480129605852739184932768960014632959998598387023688351210806995482377856721651688658041331572180236885391689646634547439966690399818500609226610109077783815601205081450828675404768619447577474828318332052988067491360027002233975356123558684757433024974039631197304109084150695242690234670555217645567654381670784071681030106598059282432187295034492429283555290231761033052979165343226343676510833480557460950857087970458508174510491313697217206634727036529897639142880074666897756751731086480652421749472123378109089164036875876813876148185106485058051861136249445885537772670974854601436225185290327741543714437092717720824546656031405580549465090085063728793390197498807502027095769276235010973187771285392755081017549288663217121050462509048527736380234627349973380629960287817913729760551405497930427403089631195270078784202299672723835015431942159278661322806391273886801772110901069315774150155519365650136999540064877966480536711839319500768959314852481091236464470040734186342592699940456797821480517363267585400015239195109922308957957326905392518174693883905363375070100570806380092622845447858192064699496105995157148755731802921384295034146277137823408372896409510904668564042203876115173199779883573457488187493089266)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2221506863381014466588960054337308170396161,34400789148326948323390906708566626,49585529621971931913989468432478310113576849125683167144787720613844656744,6470808500108398652682219358166568449010775865301715449127517050806916,16714488300617575247801397398774492,297762730928215942750962290320453149406,69453588510943373620183293551583593449208686818216632131202953906091910246081619213412102460412109541,904032306555553959090758058844574930838964656335495910,816221688603958011932357203032703407170939488661001004417006609128,2341280274930123644332304671070783234548460,11330145295695090796410666288185233365271651055,18824324433768419273541641257100016,45600675622578395652852,591068576128544782821376660094787487047647573916580338160513033601356630695431959607373892750595616893895216459784949,8478221253777267398780436618944591728845880286311457289716176307816820837658024620601620255843063,30506001937269170889537469308248824,816221688603981960463561823983843019806267523815738620000685433593,2439314162932580145161355846382709584077562,244591987909763624186083913830461121275,30506001937267399713869419969815292,37930559479656249828094,297767274564311812705121484557294510847,37930559479656249565953,250576191624432616827338372686675485450,4753999269073784573876480516875,10986197205322132572835676400629488671278900958569226838797,38944762041267400769710189517480771,6470800271781505422562950981489855529502488186347718710350735790744463,122494518809112889730990395082502111143740631442149949653095613847881606932886328442438687312053543882,122494518809102445032147744749537917503899705987297510774820107444541607690300094245931425953996710859,13712381289136182486056181394571314577178992575042369939478967138250386457933640302869280560281755152869129948330816901747427932098173347725386720255]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 273823654504012633184567286619771161854845050888340881504433775329992768840807390781831311291799634663155037362796349597038255427084596051530127395268789968725654562331519192636044274692966503808880904892235545080791255982703496552898321297619261085220562335724344769380922221874720994336120169365148295415943886059557218080611739596643887858746580232810070771050321241673057631798016658202470487787916693412195238632607932573609512033725910140614054582728258206449514669704752942207755910953110260033871710395357496739313407511287137320564180039893760392353809408619798071823005173053714026109817480558453010906723790275132803978829795211731670854541592187555449747183065912549218207149632962111291571376619340072360033218061093414069714343273113471127917526916223001559814071401775829512068430294803904075494575256400348687027323152292465552169235191617154278260140149089581451582602184770225036041706466778656430700050310265627787672513072649216848902661760144880517153194437712076628253429272636377830558273281600080659717806883731555241475787038735851821906847738896024972772402278847525673843700243007809710595029504482503080184395836816039984739840073734402291535763503922596865817889744094006654691507995740661794104689224394868015913692234003267279194002365761976673726399492101541210832445397144265594357351832942602206541564715214265084604277303419673521575504612526236111551336955047525039899336454866747970985178741231235014510471464822608015334766212250119808121544927119613934603130011920471610372919092061088954836324644138873968932011662594972781035851333685876428808341659043959327825244816913024956322229073061696646945458220536370100954091164454291952894169978572046507691374245127127540159008039614136442446602267330351024230122184062186869605481754881888455582391256085663088696201766432127775958021304947605794185810638369948680137073365160017143638773925703974688301804720710213723546062018393203607140197695220647626156780665473817486464544484467664111651877120402226760518355597167922913072499672546968060773806460790577599900519577890113020958075710805737943892584579686210304792229220719415194111841956641506163762699675779830184173953651907537827831990081756814074374156104720044132592653714444550112084873014826644683069628572227484865024133057742690312782080552895392709253400277512402968518925355974646893636636082565415528333428215871219506841530845502790538844768877637405855128224555375985148422501312103879733616462164620300075913838942867946974988552175808946790693548220819197077344441123544445979661528451232417917228991812417771794110488828295258253566853922185585833965236198560147668452216945502567549022597584425028927535784052086901106273010887078420525781783463912603021978942399544680102565390826644540281017390945967893707832031384882765147293816578173411632844679021102781732993542184301406506313432476441436521590554615559608048065296338408181959555692397931562865)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [30506001937269170889504483959415836,7062553643184441985375828265349631974260447309029945123907,2836678226773098446245709926353118872806472,8478221253777267287620030951121044122217857277614334976953485584239735135042545414688040705696860,22068687843956943137421666868929631,167499441442216961070835467190312412258,29938094473203659080596152629404772,29938936276057447385418354583807080,29856945022911246148011396324303977,4061287239630408642503328223033720097650667449190865950485265623865120237750068331,8478221253777267398791293231643948539457227622256785473133850618130376554833453956195599356372077,8478221253777267213510379962147179452802186927092932828020384382964173207533235703770776978170991,8478221264221176906173513302474572027143648687448414577736507166092296961036845112668458317882481,33103031854804450847416890883318898,25802931512559109248973026116776482462982816423043592706854842072427614213161393857653,4157626257875491744649687470661214944324014531804127132356132293648664255710635126,43242770778446442218481327179736183,3773490297352181487535102895225,19472896063534011311538107340727418,33512898678580192476397373498662967186310187136519838570895447544411741204437573837947,297767842154860811782640174700135720060,1285062417361721015873109623246424635352189,6052921093618826416224714077625256095633199155116904552448843266139267,348268039251119611297962568813996483716,353584464723875827563219733036420637830,36348465030176330060011453984810120,3763488853013203693685460870281,34400759436557670040780546606638218,3644649027684030463883810874507,99636313967584731758747347027791577578165396558875981155574924,3248457433439234608620227503245,29856964834787577992552119096747150,29856974723800044570442618154558608,30830530399284352705286530546443409,789893013085052115578450378749933850977336725879975552040679416978,789893615686770820021943978569204255658309734187960221333051581587,34888131550802225155689387042219157,1341088526040293936497535012316846137013114790730802327,21807701800297610778906505874990950031200465774987585177562499201493969622477094875725752390106659390981256410655764502417062584486306969,12162635985294587764081050043217490793349370841454796514459,69453588510943375259488048824048283391462523268650549481981720717404721434663935095519251660691055774,220660610093621954070521570096199378079,26611719850481367213785215750382752,2535573241235889011043306939556,980554908393378670689491461287,140912772126152476445967750501308441769,271179956122050645967460099145922782381,49585529598931853999101157960308534975259608359296842059631448683900576942,127615705311688316764887603774697678001,38944732321035051327637748905190583,40242806535669791468540917581391042,696981374021346674534600306441713573307588,239227716189832278131035756544865154678055144018193775989828993686590528763493400397489357,271180037271498519054347108591663326414,341258444614200913996833975057638725687079334980986063,1229767784663868892903964200413815804587965690605860309638812994163682111569431253398633995328127322825936,26936109643867417779956117622105298,140913745681813451726148126357649237204,4157628069998430494749330060075223582328978551940040013191709193487777903133598934,271180767438244250514482370692709622999,19473014850163799940082901797348569,362231911405671037298512738395688707292,1257866775377427699580484560095,1069699889406013868998261843170,297766625527204496884811687158528091365,329669314529122172874235331364729038054,4753995642296361760984998618343,297767599082865471426996172890788865256,154206026194372191734505688885481448682,14986306752853597353883450382713199085024833969682679094081021109008670635823560415285181401539822,2911754666534079754208972743919,33573607081459596104445311600140824691039460114132542932737474733505732511680964076785,1225138159395223760795908137533545806308595,282478231539745929082918361568576808182,1372178693654796198923281008507583735670008,6470800266960446090499442237067497475812104292311842364896930075944185,8478229413857051953358979541119995752484726840151433606073936692793515705594791940830320138495227,23238068033725222540990051721652917126613247228,297762730957931338363946062532938048766,124841793256283331439216978043485053198973747572132585441376311731374597883252644110411007,4040897443360881755720910546181,5392402400273464101754795451448598305646735449265109265686694610871559,11196291815866810011968004041531986138970039561,26936109663210968817620531005498634,40242836260739172444785331632645388,68633302800673910571313540075774352073075266788528573544048041846417408110669165514302107977306613007,1676351158447707014733127633763733895507530537201902865,272033990181696795770823954,14151936816946384768918169089713298085895946447763774656404811257830625236430801190498703687034135,220665883638958728981813157163832845593,45434875596309772331040014178821402,220665883638968400831200044745595856156,3307908780684068553995091125533,41216391921714895130745019278206238,297767842709465203823068113952579790112,3248480403915251002112605725985,3248459852176353591022632314147,38944762046103104012137697557390631,2177945404801116462586411520497713007830313,2308641084819890700932639740295612485346603,4753999269073784576075235337516,8478229413857051953347218302723472409096779933552011547980942416403086366728579184876178246837569,297767842471780714951893355078451471682,2896553964591018391559315004553803796129091,22068687851214777970012095779480944,1034939118681956910999056094547917210330421558386970646369991159960963136144885648122066347449,7387438453643690443154080996475721518552237169793583286102594000692667,3248480404210452950499029427646,281815158975264327168581900465689863615,1022712426550594123003260622648134678942794943696064079845905619594526332049052557056052307395,27586176753566502289896292148356550,271180767448148981820602349378037622215,4716002118546876019888950840162279462495791670334198240874552853036787570078198982354125931075608422165620197,27831225113846590698678580289163706842171421853765626026856177975121421799,244591987919674398055284643812219463144,754362117600910286976010600854432734983481694090438137,8478225339785099284375045765832095590340114539640352717761408009748836502779193192362613382686203,166737531611915358444942134709710970600989755172646833526690592556505874364483988236135593889845477881105150294334845360272738440914690745855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 220019142421830110850744946892835082983316603934216426185634977831447719432606063570163648449099625979618039660242099328625692250777503041578340082961323816557136320604302416301267727096202878610967178198641260629907807089580024151135992385839220383119216159822079665128956641967779646298272879288012143270509146422888972229820490946795308161236013650421824271368817987746643727531205371846129783506229315636736233165885108278198232144221360486165282101368043671466646007967530113903195504893713315868275538213012076860831270161674924658471903172486235590541744721782586288463950153983251793045119857191335238026994751957304887960159702617896928243855466317428987351952348617194700990872327390814397853491439287959022842987288867235368921902596533799181927792287346962941524398448564840083014911420984514426887395694288865610660247667448553907667805806520776484589684376505740009657635989193221775991094904849502839802397688654029321951226313177894637494056412635229450998657227723623783517421039253428152560006069860999994155834829138221935434687553060720814714114374055548619215703892376799031064520803669930178672076460093017200357581277644884507332965382689298319841188508875227369625853517727307266581071832878750249008903093038294206170326114702591144614028994855444659429304309608794717375075593298894987449867808886380421486869033310169121926469012584715148499186769988369919949574862245121509686602240015204260009396624802425614330849391107068524917627692420022766700052253674308857644692672451439385228431274227350787684984766142770998240481713000409547686469334575805735568241884941385186237371829267497695209575030733951178023444812358257677775276564125686694690152789285294684947189438474157267528808659488228672413750082825819303591036829040357513995410925887766542473479871168914759998840836082129468870499652456716683798615023611041547792547470697402078825889498128746877500360683621495976950144264274880126929083345942287451338692202141146500816394088719825875393940453980138271843141546172030613693425091445429473659540128478007000832687620144872043523992408167967889125960056712732457144535358305833608051718339092829804009321312097145047121162936598431893722033095585747532854336225844127419351845330927232085919857578220608659946720490026591848135136185089905058350426097537778873577287141770912107522502637802921484874973692143475478294645405850524226237636393879866132690050081737961902081472357893191860640405163091148615664952757637529708527233918680455105568143537857445526314383598544452804604983362304273204695932393337950787077203803501499657322612351774540547675718634034579441039565282220144357125262554415428089256942531382959741928095717644832946657991389476401574485426547918607276984434600904064637052494651232182318020302850758829155224898981926882009137584242991512188728167611701434842705506545743476625352542464766454255699180584022657332012451466828173045073231022738752073764392429002989082523691156336957960577589329139765639763941286964912672658009854593085336080538075776872807673711785551912908587251858370121564457035734384865045241025221562506570512742118646869223798867920619620328513793028850988298598687192604776795561246990393207480688769576579905409422078548217597634509382567826990183829051659129894465912294405258176631098625783879123778802803007111423029731292362069572)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [265863855375864335250280540185618294315,167499441600669651794444627572798400046,271180767438244250514482370662644360751,3307929331389984325761059300914,26936109630568790988305223232169523,99641144941285740766375142852618590250135326981936789975213623,99641144941285740409514193093885733737625007077459506186430016,265863855068857623359001335084450588229,265863855385767855564563582384811288134,281811183622982011441178835392545433159,40891873363218994328232226607900232,29856826164950110480574959842731593,244591987919674398055266631612733236816,13070103765463135331502226614322835946057890073998031693394,26611719851690145459447255248676436,297767842709465203527704007399515891350,13732668690003615902810059699139143446690659744077180905113,26611551471292030678585439728969372,1034939616672985752487188203836925731242731668776272492778394686850219148540840122991190845085,244591987919674398055284643813293205151,1372146789343310498829525394047396313310883,5392402400273880949522838936029883781950980178047541626184141134898852,121319354978374359577964099074269142554329829451430,26937228768260037665020416604120743,1372184007970581391716459102585496958674602,5268819102129108300886286182059,271180767448148981525418415401665832621,281816538654496022417107622021683226286,181245115454922399173920214842192416816532108355252,180786690857339584946068480707029903030,46825518616197769787405677231235006635960620501555098592421988085984077520,297767842154857183824535631713420715792,69453588510943373620183293551583593449208686818216632131827500000879436917644414141463999201729947409,1034939616672985752487188203836925731242689763139691493876665838142221465469668884058657105683,1484768754816548279447829931021461168460602287536383862,1484759985806680731905747628988131621336072186959767500,99641144393529541040505129081308575830488032295759361959438296,1034939616672985752487188203836925731242689763139691493867360025227150835259116797801617532909,9101552230019688428834180637509393341325406188369301112144973978264929898089000111157860823239592918654396400,127330048824625073899893081200156461009581439191453511779081147339865823417558492056332287]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 171946876563488176828119209958607421752106979024384000141613886307531675026601066937154919212292090922794757077011121358827752292586402562138948747765310956060518853507883229392505313693689887920587202158069308527552114942150411652979975905580007662963716558786863150023776946354509296749816394760596010451666919034577910902269933022657142184295799657138610423804352914586004050458225069680828351802418281246465448806590594862109368973052541064220441392700354859814304643848869072746400680596884234355648433655957306041307233314516096587251152207620950477210444314496068877409713924471594915953337522847751855592713706116631470192594851900124897288571665830784502832612164507317730320790200080612004606729322717213301971186944346944466690142120695134453052568771231469270416365220325887672281909904128513005682126684881496752396934904290308685400796605398799601586036015616582052377688413289116047055921208631545669005317937550807241675577622501183478477754350479177965432841109610152389456124274211501605367016006417415939268068930560375317272112651103535935572099496041600163051903650810828474079489676774194955689697142632620257758164588560718882303832565587858372441475595534403715620157867522278769558110762919343825717194434894890583236721782263349630359907792393578018393744357469187420252858634815780517233231472387441165184085393093633983752242017770246405934354718782551414507497585434897133257429174615285214521686830035027150072931263836839525895892162315083833737263947820920178618205841621404147697951914910918559891242221628653028846145017793728978867684489562616961572369543099606231543686450156548723291482006959256400581400813027698987314565763067062382201674070999777782811026109295866021774935726377004608209594165153780236783509718108800418948867704185028190829004640429617820569461973968027118491778225594132299737825700668397507810875170756293906362801044497343786632220162091021895335538954913377729889124590921066761931358349314334810012598744543943030616885776179306516946068349465100679994237282556421702582088046664850850335272848875342619769121788598083567785246367410482263001007412310776439140215493361501277927563242803850294634950218636637474462596424836959258399946480326114865848027124594589297648550075365091554041232589980822369020154738378166127098450376299910887411649964625660731614239444151106818190009314280746100178863332593394427459632737112169204073420952597073559859367818797626988346225992657643794059626446478200751803026602042766184008377469599264827276189882422757052601485841360522501158881573295657902223154549466898752787227294294617448937992630517096907490642426082275448011823368825184057770501811898891519662817382504970697273965210285878865059831204836440261238548281309651362640330759612980892941197952575471997030672403215812627710812199547777226772218176492015325154340015042602974841951035939485333728694908673959459005552251424136111880911377131366337090356991429725743070123394558638553959384785109911969)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [816260259358967884815750570060153718898282173337213378550903875758,126335402425901581114158716288687223052086152727013121809980362879879592459520766168377655,44284988404590273012962965221677364167345507893194741694126912081371605305,96422486948861823830493545395259106896647139962886837539088698,44284988404590273012962965221677402281629464678064554371299037504997697852,901786920610781094826555099607714946589953501408828423470732192061,27261037398612635400725331762213088961591990602504645639369270478517374092243353741630,3268310416200443119517873318209,2177973983284185192088931905767614252427587,297766625527204495851613866249605359940,3248500954916242623680628402502,40891873363220765341770686139246919,1075146929833914002445119222439864823848529365397385798693262180179898333594238957598452520852378295052616,8578357880238647214931390148965121860596404004112653325184131155555813001064548899750731692747081,3288098111949878052395382516044,1807726829978944307538342774961570448812366,8141604117560938647612656664960098464539896412902682372432,933977013870147193302748582864711199391066080617834833,3644649027093734715106347231571,10544838505995675841324780566001187306464323239841277159765,34401432941222511394496344577288535,281811264772426257750606972362654230873,163707095676267180627118872789222260034974231308635,2249110534226410494058810498024564994891370789023129542219783421598626780609375924006562310495,1034939117892732823196467261918628141622143813964124961952397864787689832228741023588084197728,3644632099622890358545768163681,40242806535669791144319127806847330,37484250253796350409202520289421667,1034939117892732848528637053178713467022671730865719182628948236241876644297269934621020236132,8000292136370451080625186349865170231801262734805838959468073781559489125496670613216765028217870383723948389,1034939118742739422631007098841843802501525320242806355571383632867285030550724091703759841638,117578878393911796252346905355929026242009136717683931167736246509534487225746371423893964649613502829,40242836246231324793729620228188529,126335341539640236102104889457919070262932550925213001023022215421992812647324153330903410,1254395961127045608618694414733791329656872276470719488533693273704762407701549278194974033043523332647287,9101171472046419716939565430394243345260194201509771674582956445537688141141087632179216074388558255927437688,1341088528850547181654914001239261407021875733021862267,42837360299877385333459056964807036,34060556378052528891388108814027776433706858565486831747918116547456209139491075795329,610794830793287987546194025755314316662330869061743133007862589030319751656703340538863675332576026655635865815230855,271180036964486971459933571157525801352,38944732330706458010653372845959562,1400961865891750084465633453931906459156453945992718733,15421802053943064100849452671958889532725360440308552409578151695805758382812371724686,297767842471780715394615212848554453391,1075146929833946595020740514931695429473651858579618297739352014285676363033459839496965722188154853763473,126335341635981068237054648477308661371004033023091880397384654844510934012533270405818770,8478221253777267213504047140366524609482452056745933687115277664280308578014458979128310893750675,7339764534965310485266349749184534743098922479287611804459725102906390204246688790931349017412090661387217302,216682580800657772977258060459983088040,74125583746306014296586458856075011195848450563143961476704697,14986318988000527529616722600600203327032874087068988325402727969604157902289563566058200021182967,482215084235716715432939761072889738027946321502023032074309662505528534936063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 143218600142599001438599904918175133327150418762583082313167272471248048957493703406136005008704696779440284310729502825570558158777131109302801339045148407122124275086805607562794941372512475817591271421081049909964931993247786158172542809520729309293210321967080120109221135052414036397955833670699782931766037554804957324370438726150822491903785553908562551710242257061250276010215465886996732924922260879075463915919071696326181761635171105327611405998825183249295882256984601966456157714362205544461369904342545582683296023753124613303971159678775841411769481537552079459673268786190608981313712970198236435478337272226993686747291456694173911639852465301406478867666091080100437422920188915679395602295933173059992740658050399719132032097016598131082352269257826701465529747754947952526472991763214148908539649984499912851108136674205188671712220723035874340791172728410479440374033990235942822590584302367189671788525632967785066592168876722520247711043857404112820259610445428496100855849467379186442355764579435019946070824028146624834966728959415966789223637738064264423317858309476511271474774802696939127796396376489102548983680394793513875422859313428458413174056365087871246792154964358841822124614325007397096858922774194442561638715144998861973812014815260542114245312323041861716478705016117484369307504203905456787821295175353989038519621280395793583408691241069928546013371627763401567838602884077787430197498290958014731380605228664765346305436415778126143051219981412431546508813896402973346323980975302714449548945820373763783284678815534105560107595167372740677290844849681801920350098367426915374708023714048499789906899245896344363476920652849827512161873939567856213864429471123134861877902101680256201282331786556594656858935588472306496149970110200767429174682112347961069828525466122141285487433003028593622259562727938590159579145522423551776748210219609081005059868561263474049239001267301582287503207012543519472122268049843398291423200852418475409089756092106315765309940130921368737607908516962565974905234783448441569939111535742577355400465026136896002495436850773301260556483394514082839688471244291288703005715863220172268117461877550347137627515362677917913405827444759559973679130748052271759295981750323386455044756873333350926903205493082143146491204793730335652817104428591378654863161390588371483137941165389504200427408666811977251336523835600552456109974529808275597590444724603045125655532380553497602873244819550945473382351642258527815336068610762964652657890430641581227681080724784266403245501135946743253667427415458696241242753287671141259039279679638550628791580900734254831185036984307473379546179505782627207500028221043433983899743621849604053229981953936552602564618235534125026392841408538671128301514105221277182212159711051323134845393109298049546604269187619584098639081610467832957780898066968652267872102157500851991734780188679714693350253655823614159361153728190889415551768788507252)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1047162827177465488579187602953682950229835294275746012292961909191163071984669711738417031922,1121653767938955209359599529885855183710964,1137859782614904747032616231840220853320371643689218497012779779250839897668835833329743567250901864393461,281811183622982011441178769421579332342,1034939118499831702351789579927413000186560141027487704434330895178398695985395594178922130167,1137859782614904749519232413889153511957575141178219702734591551075542288782437944164616639311630838115064,9321347339181199526631240429395296862852262120260618700103375960450924784482508522772760862430942797815196410,1034939117892732823195804559463018081325422030958781125116392283232389542851873219566410771211,1075146929833914002445119207641094148234569860968874468965426758870304981929437275265527842101352196057871,1034939117892732848525324080125935830231536089128033228257813071993742641138185491924415261456,34400779243598298606864944455756571,26611551472500956390102677898504989,5405882373607211061152705715536784959465907688975930812902356620159774,1034939117892732823195804559463018081325422030958781125116392283232389542851873219566410771232,8478221253777267287620030951121044122217857277614334977029724121201103139360890398127929589607201,5405882373607211061152705715536792270625532698086265192320133187775266,895967350459632627597507721564160105411504064834567842926246207280426277629034621920300339154090406816547,609280023460873688644637325468790726218686809990516211973594518276262279822171624836696956719218720615204,895967350459689665600523602843143824770469987854571824122173361950561483660089693408384272034426496592677,109371014460404373486023891792500012867615242289349017163223031352831859435578977139208474345328454438,895967350459632627597447013163087744605465079726524000844463427976182827007818123492305615624047784209191,609280023460873688644637325468790726218686809990516211978710621457022038749997651042825306182507659635496,609280023460873688644637325468790726218686809990516211973594473696555937311378905786025665457513327340329,609280023460873688644637325468790726218686809990516211973594473696555937311378905786025755549299768404778,609280023460873688644637325468790726218686809990516211973594473696555937311378905786025665472909174483756,4991221952191477257376868970240333629183482347442308808487686293719140598297477671765876783808079732613950253,7339764534965310485278783255075835284161313551874940199504800091353947454318559905348295458305732879935712046,7339764534965310485278783255075835284161313551874940248556630020475405678491589360307801124602406189203041071,4991221952191477257376868970240333629183482347442308808487686293719140598297477671759830826472375685614775088,4991221952191477257376868970240333629183482347442308808487686293986798551974668039686474041621212064030763825,4991221952191477257376868970240333629183482347442308808487686293986798551974668039686473303589306334923828018,7339764534965310485266349749184534743098922479288817228699218552108151689762890349131267975557870274633378611,609280023460873688644637325468790726218686809990516211973594384471791088881871218139923369945777123207988,895967350459632627597447013163087744605465079726524015811701874418604915596331524127980444142337221831478,609280023460873688644637325468790726218686809990516211973594518276262279984480428938888292234427778575159,4991221952191477257376868970240333629183482347442308808487685928343731265571748120844668604737324818630814520,109371014460404373486016481098788824631108133746329413224593197898048626465242272487201755353967602489,609280023460873688644637325468790726218686809990516211973594473674771882923234145868189778843435215727418,609280023460873688644637325468790726218686809990516211973594473674771882923234145868189778843434141985595,895967350459632627595989959617252776189789525573480592276077923702884127962013738908206570170456012335932,609280023460873688644637325468790726218686809990516211973594206016818205732866225270931965715501845424957,895967350459632627595989959617252776257192685459913550349087536899639173517964123480891957162172695554878,895967350459632627597507899429855872733939745730118407692048553242161938940733005722152295800961734126399,1366734840804053956537292051786639048026944,609280023460873688644637325468790726218686809990516211973594384471791088881871218139923369961172970351425,13350953913623580747805650853576661725999428399593122794480924811332046209761461480352572558650178,895967350459632627595989959617252776257192685459913550349087536975877710479332127799236940602061847898947,40242836246231177039593454716758852,55317866131441511660510423884552706002381258874236191903706646560765421196166152328310810098958911385061638122309,55317866131441511660510423884552706002381258874236191903706646560765421196166152328310810098959001476848079186758,124842825506664321655671462725602377800634148088177115462109940161154358008720430411819847,993848158881901505218739533760214541955515054213409608,33103031852387927499872723498969930,1225138159395223752330917742268813098625868,3046582858290833409208941545522848811190707384424476769013591008849033266396925400233317194686706636912242483430791686989,41657524977319447509379147341180510025884494834510,1287211731688925273599216377685689891085294655686060879,204621648563708544540424405741253886809805369191248,1111029324953575247660422441102220866861011497603674443185206645184224033119795319318594293081352873192275,9101552229472875678371743640829624198767789817512270256965183618251340753845951126348480437265136286171245400,18691728172160679203506986627179653358829434685660580078986083198137764339969263920029284703841113,287039593912250094205926764865189809475899942337187227095096572252468973834691350390144102148933145769405073000132911506162559834,7339764534965310485278783255075835284161313551874940199501806936000693765142078758810892510681477530087697244,2009098880077712182611919666799948358331233,4991683760158784831758849026914,1851276983629407732311812408719023866227555,128516533759321666194731904556003387182165390664934773538942128229248381664405097302135747420473273191,131243521708245433962492716927001911875465456347640223710173609797164938598634750014446751015900392320,281816538674301853677060103835632282497,138898899244985975697796474722797064129521541555005083890637668132969275154207728478751983867938319234,1287211731689061386546633809990270787535718814485588867,826535263452120697068709226683929821196486423222277216864009564250509850254473262744770423029855965784966,2308641084900911383697794528023898035071879,8478221264719592908694563036196225058380559159601117158883690630260549942419378814966503760309128,9321351819491236741638231991996234377808363121142994058316425507600401302547552596640701273247344909072051081,137805273882594470039167097404964763064373953099575340976097518344004054478063763455231631566758325132,8478221264718500142592347305961944551845894180628043084578214697816363785055269230947374024731534,42269740080219444293412437196155792,109371014460404373486023891792720922685416420033094755347936523826892237768006426585976729250205641624,13070103765463135331502226938910752933639117512372444572569,8478229413857901885846950969597047286468202732328016309764024436540023287308494313887191913311130,33103002145452433817878504135175067,26936109630568790988305232090540956,1034939117892732823195804559463019286578022020907375508258016974291987954908536506719544650653,1047162827177569240103929326727404791984866314403416939438220801330927477012708764428802304926,10128658852009804880148560889578062680390293036445932912973956763433956373830023680282760578432234105182727071,1110982845708758872300775971912307588504253252205673143459511065551757678078919966685386895010901048535968,135618023157807479528903316881176069705160674269669676601767548681276288691981416862359266152578919329,3307948675236133855555488000930,69453655358316969601894529225451511466288454901017040451290821103320599721019343505329761982047431587,573444107586028821276325444182494303676898888270725909280621915186815787228668585805491529846925656435620,70000501414310158847207697632309781007437182453726665093691711775425316868464047235104769006230416293,573444107586028821276325459007500339364344332896208087017130257436896778220941504678511714708884654500774,573444107652876194872307118357461174324413433378620746278924263419253321656922626276901137513530051898279,70000501414321100080062663615069845635853267682763426008709237619816312338165084812383369038762453928,8478229413857051953356265774591248958287164889942798197372530759365387182774273946908648433363881,8544983082801533062403282629264638007989836685962962780851258999784432231560031822180895441398698,7339764534966044738978980986109633087733105539953236251696095380923676605671311531645662214942437044887071659,573444107652876194872307118354747186670161031920088148034812317285158183764686176740240893312976470256556,949721771184803297921940570658262527100748795105912054469858469968195801118543035459482566022921753570221,115932833396582433828361886066682437393519937206921054550565320976835177472768440704499601707655867310,8478221253777267287626364435442414640444493905116367255532943436929513384868966497265850301655984,8544983082801533062403282629345517847991288605346963826112317891805343664827653539624206272146353,1110982845708791469352306451377767663033708035577760133495533492751559441922060973477131048103199297874866,7780120749545908685838247088041019499347790360036907990923127375962993139147662249667100217854625501665143731,69453655358323932248858222343049574121905140518563191653689371199473933947410551854127805888295185332,70000501422470238631873427533427912187456580660819457792998738151755234726063986831642254945053420470,8478229413857901885846950969597047286468202732328016309764024436540023287308494313887191913311159,1034939118742665313881110128027315235189533297555026429249434723018267049644321620871142812600,8544983082801533062403282629345517847991165999714460845221609065244471195621636225944420022856633,8478221260739914251314054168799766406672779379208394923460491850313563403177614972290417851214778,8478221253777267287620031834625485973707774249577515997446344364186712623803067177996331560053691,7780116269235871491200123926107863833540111398414438526928167571801235059882060720172639567332336954457041852,69453588600573953168116509131102857864517286134448610663260870337575602791809028733231651102765722557,115932766634753409259030238068405963233869300180166054092730170880084302913099086778303312177255263166,8478221260739914251314054720966434096584910408151027939818838850515045852025062644093673116117951,1034940113996222162274934773445915851926957126582305315235876451812498534678555335747778489280,126335463134304463168326998711056950005210740168164012692987904038924811060401020160027585,8544983082801533062403282629345522785308650270452470116786450211999349558818793035688787174337474,70000501414321100080062663615843016482802996569028331802257788508311862725260056819213822549637049283,573444107586028821276325436771800592488662381162182868724595812577536768627672487280206153340485359479748,74559915868322107894776917735947403839131946388460565621522197997862475506141260752448957310320221294133065657285,573444107586118451855873340339176187398721525759979169059149934982401131836401705031398947004718455565254,70000501414310158847207692204445075706878537852438719421534128976247552889787561994944756520272899015,8478221260739914251314054168799766406672656773575891942569783023752690933971597658610631601925064,7780120749545908685835760350205013555136487545300520755262646868242551948752201529974192632201449302220975049,70000501414310158847207692204445075706878537852438719421534128976247552889787561994944756520272899018,14151949052094225585554961427200104102789468951981633520589821328201841981690955097213600912223179,2341300877882869250991842300078456858651596,281815159004974888111431009471082802126,568963797815958862357137024232956056943937412513287505702652778810308078658543952858063675549133089909711,8478221264718500142592347305934978021352586350580224974586095355225123237199275289548976145148880,24978190467495476760430668757238696766329662419,25802931512559109639893900303788742670275097093804817820342132579717653803063971687383,19974947091484538987289955733162593082220706687895041614504284081702068314142673054680,568963797081648111722702062992446009981684775970856744189391583390397584890340215240102861353501604293595,3712296990905268525975161793611069621787386893633977504051062375170541755208796656224904483185777838209749385440798026728,8762793323500874074377705727568874,402582038136814802204470253,69453588510943373013077032649909694077352903934331696900989058911879929731755177234857816872890510334,454395272042406190998285112465385255502916014549944929283538232794673009155149426911006359584993682589626493059574783]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 97590229255767004153385017412060548555152911286909846040823516922842117113309907764737964907144932941175024523075213037134647983144612247366902725873880419107348572755508417016365762964366241483404227428120296469824631481480618917813910869810682253391613970245074513877255351374840214620281496892216628302444231584236510489365342014061023684141224354846645308825936126119596788687209649888526063102410304026539359214474858577895339734719567160857608345771823718206507130340940429898059932917072955572014025359397690098388432758009436898299368412708657702460099047513967787265427622130921723513706149204835045996242824864099519865087262945248174119459371681647139512952963377306814012147896925431798564994129937290787380339420552810760485281810649519292904299394684847253672374148671331722573317553427742837359968197701531745009091381773160644276308351982490346101294483038461644008393250484561347995418490659678496427319603783739755422489553238174792750282575996400077190570077077271016360769755508637479648633283352585546944414806995553807543885877926626032729316131297172091611513587526978526695160954635888251693601911402791536458508162630886389270066496748998430241874373355275615652937134266111089505084433439680500119311989313488019783013970953832332435030236937399762139021937842740055585263378296212986181214091062446923697061056684415383212713993436629799335728544866657297782543956090138977584294749668864658130318452850020166852482435606984727659611529160082143697954229931696804075902165129961316526014684308875417303291125835459405052764176143706227662156655162720882581921950263224265766881553379572785122064968095315181689070738645737404289691873990623940901709866270968628862894456896324414466566531919233897661098268456971103361035758491350338511587433561633605330032957834629099285580881948959737515000424614052137261778117570169186409814643580557959809860884403271813150114791101719907362395395883225864302631193811391507832417956863677022959080434859142325799625040611562223147676862588189531333593449651640620546183257116372201538068093946589494673837735582458659135792711003831460599266286374575300183120008269119409272112208231658397350383590866946786950051381527824443601120977610402037480479390789770265289576343880093695230289741820649924146361481868362457010421876422715329546077241734168867612578629614110560082115165532854963472765136445711650149849271568180269877781400312819493367323604162485382420595743911098547096177109257375602785857731088207137932291739866927140036145500003953357630226166728078680686094399546408946971846115337645105799017566885721072328003306465459443171301985234090912545569307018439634403758348012845636063121791682991230417380586068373365997720347443145943785360102439608664884983000658395097364805402453075559770130871782242355015930333554591104268220901419057134063958803122604935620914464115029574769035157515860519713803968362430696565106585386376510005046198181727616794372416122470797620065726143306713512817221534775697267705014235528498990341778574069407963746633765413908990317511807585981484619758294479047637924936951959418625681759758314358089951991551305209663662731615232290311846007952004870869985717249122112883139413304398954774711010397992993148634317812215653485981370787707897752861962375427988716593929608296081023376547320553570085994289812282634078466577512531322558067110783673045230661935017852566117641526105533845814922394740524666467832349365500510732)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [281811183622982011441178789212788632603,8478221253777267213504047140366524606670212387604367302772244897835801988089986112636445037538350,568963797081648111722702062992446009981684775970439890432479942826030050963379560738301040927509179378737,1069676919372557115727129193538,8478221253777267213504047140366524606670212387598155296332835298839926597423138384953532047535346,1034939117892732814148443254439273023275172410596236243014190051005346921341158114180190022975,5376637732640971327893898996010802765276533643262456584242979231084659932899352340606331911684799778120051232459272072512,1034939117892732819577301878643258473361317001212834160074644863887949426345823439911703915841,1075146929833856964442953266234540318908840723858587764420072393247267652838798336965258581891095212436802,126335341539640237206519111262575449380539931454779465985718223011083906314644760150781251,1034939117892732823195804599909522912471310796066793562940255200596355996227441737399963594052,17200721430230537551976871223209289,14036408005470609760543359786659149,658252246127224636905619817128733376213526648340402136964704677198,1034939117892732835860564319794476955778459603802748650870832487144532358040286414690817519049,4697654129344748103890683895641671024110985072578279130747587121888708519995602209814449771718708336953241059,8478221253777267213504047140366524606670212387604367302772246891677825390531848152849183133511151,1034939117892732814148443254439273023275172410595879354855799994204827510884324375786313330161,8478221253777267287620030951121044122217538506567751511403955468602864939104752009716813453700607]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 47640448778215047621354586416746829303061128814439421958829543553712485188988085509050731407302428101306282769811426935937838463048662126428296484150768666975254870781362243082395323119294199230906944736836253549022386692935356914099475789645131582549874344793487385843319455023110852035276599679215707404799793638414569191988489563425063146968972591154064571005126881048521181345281324009713590835774503431566084544255339518931946284767279584668340628957652816427645514425266935425021177696089936734041601237936901216611812468659293439475328599954135476253274727010309509879560849606936669669821582004862721467688196550517642345556231123355009178693320760780221186173414764105032977995534798709712960806301235145749474536118918066793396534493909077003755783035355670767666942818287691846389611753417551788229544565703856771012190489252081869262578425775301660029311619857404842499668738798186810568743445975282407881692937407444646023887512330063260876034480234046331146627683595892230225733828640322401536707239125185925698234773946496990154204656384714318172480138167643741400004449520348521309460184782305460663817344636239526027984204805259102581102826693473071391762914686147922663696420327424416118020796465635694444287237604695571961616515601358467955666936136865643393838933774691138021059890060759026419463347957682991210026677330389834108222508073608694044435924069650369282806701810525007513467859624065039697263382599152998067484765445212852792359217269707693745573307370624048111425375362853046615709890642282578448975959139445582795249851491185299926450036728060035463549407687798941890559041471160178935552347108704547031081758404435509186792867874296314973739882886917405645276997077357419995637631983480572204778328127936121965675759016774887394472150696375605750184326244330587296587005737290141977569887692370977947364396476130537713421512434375650577543892278921435717805190710262019305399390463792202210520558906998892457530344732322629122759805799112774962123905343974327715269051521223388791549560576370750840916844441922457108043372794571462115302359375813297949052609174691511821427842020383515664003719973145027955237111264444595202841479173483448624343567974537601971574361195045595477992456395845983407825064025952473712770761625759934009010457788821235480533395379928883175895773843550381654182621704252589715043544301169997208272142178814335436513782733511967619515629048878172653987758970690367421781024644346682380091285016653934343568943924713327991379781596299210578790741160876580422523864360428643644463190263295438869218454480577215048153677180203059448560282012012160829502008220299275948925759165870170690460157391771598690834706500874095355693293250718775354587922937743308857257031882531684588635322659282315168056972482294995826486790088745806851472559456848702084767081099282715129956426201185950772661902508548546076277728681974224348978911781688337128520)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [7339764534965310485278783255075835284161313551874940101410118237490618097960375652220329968329814300082417225,895967350459632627595989959617252776189789526175984264191345413701762889791698694430606265016894137413422,38182514085995975939713776090968820814410801935517284079780613290358961159085010527516351965332698977283115953967,29856964834787577506092983079448368,69453588600573953168116509131102817418013459251298670627077487661719745635764407964156924565766909745,40242836246231177039593453910535986,69453588510943373013025154173882569577842379879204088187424765963351639165106712758903912882795294515,1047162827177628525653618832619461660329190762612237813670369609299715679295720815951177953077,8807608129509460633406830324155400156833721984004896409389253181668449500559742977045840658862205373971017526,8478221264719593027267472991737640821458988292611421106381249141999810809351279955024323123719991,8478221262729328628609300290174029928702095431268490444215536883532124342433784324281036620017464,8478221262730178546249649046642557193286330720790146497207622194572672010363045094905813898735417,69453588510943373013025154173882569577842379879204088187558586768096922075005593469584421901673017146,1034939117892732848529299620828005361146265467428497777072383542703205001406565536946504970043,9321351819491236721272348259284824632120214290944472697227241219432061222275931379716364145702120741874544444,8478221264719592923517761035102329721939385724827055669851342881585865429997284683934158966337341,1034939118864082119644555627297324869971532719321917698539522558328824645163576980274403192638,1034939118378414896591657053697016161924819587662801825808142645809622780645094121375686307647,1034939118378414896588123359567459393265652992661315988776487678015871542728850908973101068096,126335341658213149370619357998634290492672111330925169281812354972539505106710331129966401,1034939118499890989715368588503896847062504344860300282131828990718611428762608043172514869058,69453588510943373013025154173882569577842379879204088187558586768096922114642645055393238575663394627,69453588510943373013025154173882569577842379879189118391305965625435901913858606348647332788052275012,69453588510943373013025154173882569577842379879204088187201736731301332706678911056546913591106842437,69453588510943373013025154173882569577842379879204088187558548654477822676943482548909287375202529094,9247955383469784257010539413031944808720621471530454911262099984649863055542967116721153804727349713880330055,573444107586028821276325436771800592488662381162060263086977397533874639995896942627693686748286424297288,8478221253777267287620936681192015577116014810069799057091110201082443077720753025220521412898633,138898899244981997111905223568651699796988466451458968097030452410188801243357027392446286196306456394,8000292136370985085538278361560630772007452463449764129885741993225289061052473533288453301372873349485670219,568963797081648111722702062992446009981684775970856744189391672587931201955751277471836915961436055908172,1191613656427102783389572318416586238530293246908712786589093545231499413787724841481385577912315135766349,20991059112562293582182594442213058829279426212674779073576749085652731406822927482661128322835427402176250958019488171274062,1227449572302012836906930398311618651688268858197502213377733796130593057577044967172163165521943701073743,144640432397530440766345213815293079308584998830201268685913598078511676669155673472143102690774331216,145734057759921946728531464928851889991261583545647874904126483381716653168755361433754859279285858129,141359556310355922879786460474616647260555244683861450031274942168896747170356609587307832925239750482,142453181672747428841972711588175457943231829399308056249487827472101723669956297548919589513751277395,568963797081648111722702062992446009981684775970856744189391583374061372091788680498135837930173449219924,69453588510943373013025154173882569577842379879204088187514012504277466487777902125715039093950361429,1128900803646213898560856861939662198191766225053421662550447711128435068867060833252915759191255540674390,573444107586028821276325414538813728852989632863015447321914667026505026794902338306973195813345615261527,31402720902681332663151440309193750116427124051328478675244393956774388163248593757787117902076712846271469070576697844281176,1137860329527738857576644559138928423841721329747354071633146399462231576324369997159746569914185517477721,17756427175210457792722766375788841225658256514500271538928701278265364530403655626506265006550874,568963797081648111722702062992446009981684775970390853572346404857681620477276978051556194785259214188379,75759250501384472933823887152892102685551573950910616374622467339449805984910347662487797044809163230643537162076,69453588510943373013025154173882569577842379879204088187424782296905738336156379159948531732637134685,568963797081648111722702062992446009981684775970439890432480165849815589881816022341725622464860523704158,69453588510943373013025154173882569577842379879204088187558581323578889080713348842227311415371345759,145734057759921946728531464928851889991261583545647874904126483381716653168755362466916651392531804000,69453588567981377546764732655654266419623976647545813980650448073603577695448423082293006890073960289,1191613656427102783389572318416586238530293246908712786591651485318150309064775302269522877711590684208994,145734057759921946728531464928851889991261583545647874904126483381716653168755361433880968866287431523,69453588510943373013025154173882569577842379879189117295135157916926652241824354894520286997035200356,8807608129509460633406829959660399213220439275384909072886787174785190200687234173451435159577483242081726310,135618023157811458661170221115450019362730252798005172282477211963094599882498818292014145503053852519,8478221260739914251314054168691920036178019629776575768207313615701411422053999313448709140885352,126335341598927599681113465941765946168223902510050937133004386184337222094658808754319209,9247959863779554453269172461034373233308967634468248719487853450822162451073585127057113264280886665164205930,138898899244983489081614434836064114766705872958485697601219347245578060324601780633655872594435485547,1110982845708758872300775971913211109827644485157186562937618922703220250298954730851204327698224426102636,16554934467505795803875300216365575427758043496437028884414372573508863227336107514545831382462317,1075147476746760331226419650600642939030377142196454996121877282629236882593340712381471440496096467595118,84176427118044797363585663908067999884982756126845448666317627333350067794398406991748592744860935469337015332719,9761699073450826001527376432468674466040162278676175319410281069992626234498340580040705416400704743076376432,1137860329527738853598058667883250929135673035490476086003263327981175958638970452473499187140429617409905,8478221253777267309852112084685753643543510919211067183735230485919474085036227501480066318184306,1110983392621605205558289099412018659782484217962396542613441914869546410351202459063995502482428522508147,1075147476746760331226419650599738313333210609419708347801496908349133210838140395474913178121034646269812,568963797081648111722702062992446009981684775970856741196236363941180928820928311967337776795381340942197,69453588510943373013025154173882569577842379879189118026153596416455406637884526424837178594884169590,1137860329527738857576644559167876446151053672424552143458822784034239763053525942802789442781988232736631,568963797081648111722702062992446009981684775970856744189391672593379708240828566298848855754008176996216,568963797081648111722702062992446009981684775970439890432114567427586360975298670360949957610412584316793,143546807035138934804158962701734268625908414114754662467700712775306700169555985510657455689264377722,568963797081648111722702062992446009981684775970439890431383816598031873774726797113763828662768035278715,379113286987879474871164864361633967295035988056628262628975345564802077628379082087394580007928693456487129858859166989388197756,1075146929833946595020740611292425795986073428002505928031527757835164618628399318136763428658671387783037,1256566253950259105497863057237709140457926583667889969028184453495676774441774170427311595819028206169982,8478221260739914251314054168691920036178019629776575768207313615701411422053999313448709140885375,1356792295580307373690886933370103774330501970251166283987197551451144041410616622117365591936,656327848222774820299548217286474946933170610749811594756223050669514151965252969934651867498436351172407174006681473,8478221253777267287620030951121052350142599115972814634411577643684436768975888663804901494730626,40891873363220322493805533695619001,949721224271989566192170607164173810834396297250295911711811958365403535666005060482770654128276796190653,1633829188361797481424499961215583860612658191651535647015699642461046719641384048259787501561,671146742925110275854119026298485016971129019818767869195381894019226361327456736891273341680286897536010298599059455]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6303407553763139649255702638770621286200274592353964620478112956504212577737665004922203872774784058679611954939904134955886164083525113313154314995776380221210102284113650814272364332961685517072312183824821346254647687096636315455886058656744951780804495461182720011347602723890943822348233397404068029951813973636567728540586279305378109715243669788506627680537276802453128395423104078441786483186859388759886378094134080735961931129494200309781416795038704135931932655831016740385355160754666025683023930861001459255859165980540098295508629997447212904848359485671543095385749850053631128323009198793689919485141006705416373841277658447765087872388438255661769648568577366443971213508203334516381479012563910638546128827066000041423936543342229566895320955185778504145855118004858396817639557876553744005828940856450770420876484197424670203714000962702757485804699091841890168846528568603353774041597894769120018336842325003991456603472933559249796157200052161481956734258741200924817596771305052769838120231672445394831274862345500496139140042509306026886942070409497548510742866795518839888802854392882960891676468130596375576336630116984184480062000624189408899086370047674251801266186680740075481228815428460019634194173305645012606899132465256519690969881823122708242425006722916882137288495010424331179589996996926417242752023315935464751211522095890405676639699807757622019633224838628627511288314240010594427604997287486428658976643203149740927953669399418030721081808848193644139207484659334599082622816118402154262581247650120744601961792746728740665018509727948936164915950441214656612240721842976570125638101192131250607928997392824489403922703858767443603947074751957457797129230770052792457277852449734127207833722452742088852652472691558454529465685181968938208735413326653029653671648779537316326022852834070361565714823765317773829122689851667257526322648061941557488742302165777784386025913770673225394330544140980193752409321624783127367968636181383636371555244980678020314227491005837509876069751629120342204853350072829660793255201591477385669944414532122439408006108394786387219811283175571731646368637885370292801877883306669183685149720253313640587227612960983751852646303933145592899172288732271153692552959789465738632466787958473681577117264952293915876938404233448177246436581175036613985964103261450711235623674074142155252378097912443967987857908260408712002848796029965407165042193311222656831081872556351819448141088654019582363498537663312002375043686809177495032696111425431451931932094056540233056672004576682064717319676092205311252498360494438456648522205051841662606167782254226452797795345340896141627790749121131636000526199236483312197806500715703266172819349676029542928378067827312292956225188475561673332122876042147318298859228607026747715517542769390094051261057504551914556703528198291046901954543612658729146110207398818211991149815421152998070975678221042227631210309381360861350883401156832998687357107089741916952569324459870499193193686766949611534684579011103877913469002759168544138224428773059177609443997857360173917793531133387968444118159955369941494293926180131457351568488426454873637400712484708579389218754093)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1110983392621605205557985542559935054311245493595832682780460921814668120835015070887754850590155450986534,6110449276794632155042949567147752056292030815920271230885818415340418005034888553824705963327016364406845484,568963797081648111722702062992446009981684775970439890432114790440482864152265101133546551690155868139565,38182514079275920025455618457879492311203526121487175079195537325177150324432677632735499668320952617214387793966,5649297153345994412864626760363943792549086828226258752574688057782055067291933992196673642811691079815553875290871672880,119213642721927927145737205283968727661332114925527357949106452236513832444439682869178651721731256370,568963797081648111722702062992446009981684775970439890432479942836919086704849591569129028365326299017270,18056788127435454350205378905049411550986644320679601392886792047809625182911000898906429064491064,10000222929514060445283424311337358211756433972259034551444826167818627257112467068901854481150767881668112443,4660951425692861331232375300034117715316006792910300335009507103762800108047256083932932674414825876966453309,1034939117892732823195804559463018081325425024114134384266039237045044887642015881695032619070,1034939117892732814148774592206849770714749127653816550918176688170874796922695521584980013121,40891873363220765341790477348548682,568963797081648111722702062992446010156931012129083234692979213196419928934729405516412240446238671089767,69453588510943374530809336782394162845865940708028966250566894909529156970243767949341845447560507496,568963797081648111722702062992446010156931012129083234692979213196419928934729399470454904742191671914601,69453588510943373013025154173882569599234742691538480797482814110890861167847693098278549341585125482,568963797081648111722702062992446010156931012129083234692979480854373606125097326113670053578570087903339,568963797081648111722702062992446010156931012129083234692979480854373606125097326112932021672840980967532,568963797081648111722884217856532549914513950317632738934266069998486279738963307208605605468077658583149,69453588510943373013025154173882569599234742691538480797349009639699920867440996324691775899987718254,6752628889271852178293979417832336399715244259123548711560067467483393435730224186369063249627467780779520111,8478221253777267398780436618944599956770744688395341934501032334209475610180978032815494175764592,568963797815901824354121142954877184097574614736655735811094885523402188160145821602844990034847912276081,6752628889271852178293979417832336399715244259123548711560067467483393435730224186369063249717559567220584562,371894615992552173485908900639625330324844201818217577423750705054505163093832078605642863657993498613716457932042355,69453588510943374470100935710033356806880832664186884467787590666078535753745339954618315404937900148,69453588510943373013025154173882569599234742691538485913585994870649788993873899226628012630524145781,69453588510943373013025154173882569599234742691538480797482814110891023476651795289614064550643085430,69453588510943373013025154173882569599234742691538480797438234404548350375128642426987287636191850615,568963797081648111722702062992446010156931012129083234692613837787087203205178484308233169691324687954040,8478221253777267391369742907756363449662201668791403304667577550976505273476326026096502814912633,69453588510943373013025154173882569599234742691538480797438212620493962230368724591100673558080237690,69453588510943373013025154173882569599234742691538480797438234404548350375128642427077379422632915067,4660951425692861331232375300034117714874295026715502796808018529643503362146569409987839923507503578002600060,69453588510943373013025154173882569599234742691538480797438212620493962230368724591100673557006495869,69453588510943373013047389875064941131326679620778316082283317367379489949360755855572861813166026878,69453588510943373013025154173882569599234742691538480797170554666816771862448127333287545624709935231,69453588510943373013047389875065008534486566053736389091896514122425045899745328540959853529849245824,69453588510943374530987202478161485281546836258593732052912856645190468668627569801298492318887817345,69453588510943373013025154173882569599234742691538480797438234404548350375128642426987303032038994050,69453588510943373013025154173882569599234742691538480797349009639699920867440996324691791295834861699,1034939117892732836765190016961009732525134864042982311914762443172923632458042709059515297924,69453588510943374530809339496713087439646793999112077048292056535870602261627433686759641075977138309,69453588510943374470100935710033356806880832664228790104413316290755698064052499135334246877830951047,568963797081648124156390109157073612305586536440505449833951452464894477224266396270598377412103107621000,8478221264718500142592347305934978020348201009115805517899388168557855501505441624740021963698313,69453588510943373013025154173882569599237153196696565289583319166239342775805410105903717903625203907,126335341539640238642082351395012717166969150808395299625238482381411680633434597937492165,30173958775669616609617130743986067342093342592918774101076299232831315811470017671433,69453588510943373013039979181353820297979457388084215712537593982725084595670185888348957833133404426,7780116269236138489579614039868162305854689835055443974152449116448171485736759092438372294960512049831063821,4660951426513180656703341807979592384571631095644199716770094395795771625198308082442891128724720636653580558,69453588510943373013025154173882569577842379879204088187513968944145761657672855631994506326134862097,4090930014475121151903976183571287759522658112568338960674412168783679293366743314,29857420399141067405472844320518420,55769494325649771155254401534223484497866443597132096258409013858050257175,568963797081648111722762801050768552275523032998990672724235165254170761648093185122289428499195240755480,1034939119228436288462284443053553568572763992431790048758411280126683099325223677832850419994,69453588510943373013025154174545164223284050283287756656065050467198609361937761090503304547443781922,171958756330813006493512931302111191540962120629263165742169291913266673865116111983578772099810278058041056938438244874674352421,1034939119228436288462284119517737713379567276123252655403794988067707680622109101178935685426,1034939119228436288462284119519384021749195602048214281879827041936105406047651685819389948339,1034939119228436288462284119530902553650444044343299066157728495470984557107086744862830211529,287035792658861411484986179811584096514645175068077088490151983483547896023078194337100021056809725643392488276323985694470025683,620645332305690630040201890952404109645533859560919562256240326234990090899513209627158464274794990317222500566675935,251173976610058264717549983155204254661066186631429937928512671205676563108473057494446567,691536856313177951122771548480310985929192,40989747229147150318490309291533448309485714620772528692183345043180226815189958227175405341099105662735488127091714186916351]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 135706422440902722853618325240323558042723812792309873502612646648338982131706592196525966907134192145447274611310212428986591483851833299087918864404229224260060877892937744176315805458515158124562341275981509667156768091778208564822868667344274709662890725447993348555909122422890818844794244862232919275622620578751159066159301466197157842294098547397141896249535298140906427770397427449955701682724155456195119733729116172910481723477551063420229432167166458656170806368717813915747212752059123482387164776905812442977291926382732492832001240087729941604000719760306102142788395868185244019080128128738393817857983912124492138607550925998671819332471321910496360210905632526233735134274716332502489286053359696940827824540964627270524375611702258432706802104609759985158073503738981465155478025099243092900724959929860993965477441811959044377865090040499861855604021532711555466119873585622420909044667832730434651332084570624249651175773214722526837388522180863101069428483516074770896010934735949938769481312991434171944292404307030900276515786823957357288116466737409891407788751568286101725403089006505519056246011755610106538337199607105702847847586247733519216400387068659302983188643423236227109706982926955098512628281537044891408264488982399078089779319251502172577517200624081484908743640996065972820063285542338988056225911618144178048429577699572643542390046912621291638206385517230229818328982750174695346492253693302174309265013980116978704666593060943689789388962067889433426908347739719801107844518835489731730316504199485248544009033598842319403053354237181884834473599657084067594751443404735150757025112092162232964236721639348625131685663414482110861660687026021077289490203430800767383765706243088315839900522572310420827443477622896032700750565545033393582310663273610511085622531641188448311661357428620478488514035295544151505062972166587011616017051361001404978288280752978415148444932482265276828441760453005300623166837502462289852035701747122713179030793481948755894379432377013706690572593600516201440079736965769608859151123500394657030383944180544973877927844365504075208166219883074457392464916926541976829030107669279184140713275772086522430542531684068016168756882217244958482886242504084917674334934748237402691369458834094745805399235751647860499215735421114145519646576788108445935554790658864845956253862609489651234648970963936759203426554464007756503992570821282938631749254202455203566939956915988887756129565714156273225339789844532519603450863735104704076316622331628466889815136179346100890267854716827860102649875976667775697566065524239980419451044750365530134904444417539323599259970684663958776925248115474859849258123523898683645465908682961819671073741436898191424932363551142113465278571370513322458026866493178003119988823742743053052615658796891661019896061913976778658631785669305442795816087312491876786014841736745971970413689844267299395633754934124461278888363561170787384203227550066899135042265586706739632388268512916917160640004948653478125364953737888953163469768209543574463308386382005693908795269316078860784672752719387775704107319214659270739732)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [127611405044653496876863248429928854080,126335341702689976618931166933317591965279207886696593870852319460503466224019612664705660,15577653234929713199536579652268672,251163473915550153053902676060802176907526222117363417276849137192814714598186831123329669,4660951425692861331232375300034117713769961684753258325757946214531194446683057341571149711068530374479032979,25802953768161726200048341453633149802147927205051460178259721310918781169758298550932,573444107586085864751475633498211642333146691662895416342174357492344513766349934298217022957716485812886,573444107586085864751475670553491326943668619792454098016660158449870016983371491082903434446630486651543,7780120749545908653247661002483343128619532892183361905633525893615644833454679013390826602845736520275571352,8544983082802383009717168142608174034533743806917402544359323399813558023027298465861648137695897,1034939118742665313881993551546539587083448172969917324800112886660352536143251867875208704666,70000501414317121797728250070297834148051334010373303047320791505642245842630155080265819711393084059,70000501414317122040591506184597818243245555326502778013667175652774995044575599669875515139817583260,70000501414317121979853458716459934551688205259348943669752150461229151741426212145250753229218755229,8478221260740217808178799883545053264169554290505543369771083859202741620109622501449177149584032,70000501414317121494171397986692362909326967446513470066327736627352729655241978839613927438321562274,8478221253777267213505856833661346788918478241339010730059846082102882528666662281261449042047651,1075147476746760331226419695072042211737128446057301084556657435839033181573652103091816133726278638482085,8478221253777267213504047140433927768766381342903309364353710835995646395725066486309606765212331,1034939119228332536937542395747307684551485787962698323917125500301323736885246212992353284780,1075146929833856964442588956530793679504984734905100126324113962367864294572749191714315888688185934459566,69453588567983864284600737693362381363822046454741143929474246039154753637938434407916053951441646257,568963797081648111722884217856533102121624853449315826326906237130102011286751295729517632935751309177522,350923655655844257118882007346565788339,1292750854448194263265023113882812438319738352445680153476378675397052441482465778836915588566683779392270434266773365532197153273224091805004472,1034939117892732837669815714127542509271756244563497134840969156747545104401152466527610581689,8478221260740217808178799883545053264169554248599906788772172823892081444479487324557675535119035,1075147476746760331226419702482735922925364954170229466577102995129558916531509096198306020026472353346236,568963797081648111722702062992446010156931012129083234692979213196419928934729401889634907716334852879041,1137860329527738857576644559167876446151050380611968478917243336324893602181934676069956678730865117868739,137805340644412554104144580532984684905360495827442408800490527472528033039913736427719533483486458568,40891873363221060489695656701375178,1034939118742665313880005713792345738539526944217603284320530524118176023780026722768350458571,1236488938708981162109226341592644067129004523133641790969642771993198028156108364367371501468232206004944,1287211732179710479923003828034530023187665664093729626,126335341539640236102199255856084517431286992967819403676814187567812645683669740304839529,9247959863779554453274643016634883600249768338796193988673919609603773586980695831753657693535149717759046506,38182514085995975939713776090968820814410801895072424150173449326522288359262449857442238354737735502359976588145,69453588510943373013032568487642645541445682739134603604032612946065766802745750136998210254810493810,8478221264222026838673244864933925099858594285901229602270540824810197351226377101117636120523728,1034939118742665313881110128014150394918656524219545860081728428567735351063244815285939712977,529528192921464270187647314099553460436993634501703275633703160441434568837612826927739492980651528379081396258616274,70000501414314634877989354481235742030751396251595109812086796435359877666282991182958765777782682582,38483182627596004389643719827150247031875880367409169579974222858180593032921856321844442049498383225804749386731,69453588567981377546816606606123436409720269966781956776845640097993372171846873945428787372838990833,19808706634268749160142107368178551032694114354547984235889584588325678463412946901922247773930752647620831572381055581197995615763674111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5689119571709200508141964766999893558675425870036214140256339343083286755308252719066411980388303107125694445846296052011796028718253013179155015270339076920380687203599580773473563793148096285321793421682484974640080761255848486562207424035678991745528468568361348505593042978336971513660696425654367782467981616327607107288523195892097048991846965572464515584511759468255539603934261092778484341091689924362423784772006506673793089732297885596323732947501427743802633511297756913742004981014420080043381962688911237504380212904364293698071949731912058409477749720951885316577588677695476809519647464843375916490277432625373834855449725036891463613666407330555528321264807974682948263632927248006473395957311110933552111381626860676657157684314371565933783573603718967823695891820600072108967471825353557969143954474542459983978890461910071606057317467287861431175379099767554937638866798229625687726747237702005962073216872585443629381374659731071911407610499954495474525098665100788732125582238358199858867391862055861497059960736074458395646370852341157566814408993385200683171309800091425235120265872585800098888216442108086448657485746053609328045621502565170678243358174083060255584011826953606209472744236893476325493348192636202681631591355949668028077988838021123119319667646606695537421512655426552452844408882121781160266164090047228328375042884858409260916174590868342616638304326903007188223857439315509280889569859927473004924773145701134037892772900273526330379093117314743985090965098195329009420751173238435657799604422861948790886601414721584560726064745405891525930344269711666726294825229546199461783801174181399204902978100642384598698335838808539651909668145794353605661634906996474760180791951524036491417996631899915968328643117007378458615289916618648309356302802296779560687897830357509394133523352095282722062531017724826806087508222116596383771464320992730331259193139701899588388829924173392559688696307972407341267721005208492257196603167474969337278730824700569339748808930795076919049023597230678635916044527582164765574187417385595978973001601528962614670484713256482735123507200334131591002669127312080151815257659237399721200787007716538506395572595629328377541818336940953964757261966472933032368204508531723699581408674509262674142046081061651729620485891548810717296152417720741164576533953943688204223927279516014898460138378110429388101606837749131081844232265356003586538347037240003646013330815167538390787064503670058085719218096955182457378356665184379636449093437676626662328943479466709474034725907921581327327182827900345296364802107339029196310493760390237511664485978254878200364238543602745180621434079534898811290754278513466279089241076957285792157901876939836162395563174532372935621039458668696183384742264036474916810094992601547758946317086185590743969519056349626967635360257555673388917996733669878617877431118075856948245260450116754328906587381714484456564928705408958780026854254431736103717519765684949351071083580338957286448565301317659046047774186192534997623043414717008314353469933261)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8807608129509460633406830142030198750438032262601948306011779995640841503734779992584051946610369889254356051,126335341643391761948242884984417204411560059125701150773894218596113333407447961913373899,34401264526974030852446775298766029,14552446621329092669157373691782867454347182908080782034251649392075785027835527405680149213066446,126335341539640236102104889457919070265925706278466690199746840029292737540694538002216143,5651749553596617852720785813075810282336617808299674734135460909438275445326739844481801606097604824784811216,573444107586085863756525618664225437584448924552333915624550415202437762538544417323670696190191482287314,1137859782614892520340727591478918074078645278352126306164962885797232029355774966157603603243415019566291,16821932846996395246220933685945902554907161194157335150524054931305191790453246769542309120947413,689573290951014021023525047518050825288660988646824608456131326170293427972561911567980694053761537431997370970780889,5229161496000262736144474485980,3742627410822363988368253053140672696926793508781287387438249161703497832166864094,38182514079275920025455618457879492311203526121498692606686885455341072896995715879233746682570046192153203422434,1034939118742665313882876975078928779248239821720288778597556318201949232993157655775091471595,8478221253777267213504047140420447795433149349900539720334911628353321953836103363704257024996589,8478221259745267778521621863989788813328977161897818378954948384174970809769140452398661267207407,8478221260740642766998974261806283427959242501140990547896830445039341351858938871361518151251188,36835133924359249272897684514321654,1075146929833856964442831842018082499653671750380868253932381140205087405207317159051735368851628826408184,124841975537144592135602866661740288854891104005685976850432295575234473481303832329991417,1075147476746760331226419695072042211737128446057301042651020810107949363410149532803643072310122075239678,21807701800297610778906505874990950031200465774987585177562478393998601442032859794271008934026583921991463442390601713953336507599271167,70000501414317121797728250067647428744565591342831397872413431577942550315101338243840370918283130113,69453588510943374530809336782394162845865940536374498435140900352634929411793419582118352533839787266,1366734840804053956536848591323131523085571,64639671994205126202864942481877066431265649750671186893998713103738908851370790164302706441290542043720365225220,70000501414317121979853458713809569589769976253463972959379244863861431977827548534946988084043035909,67943300785909601235087185306251833913695227756924183032181053081956545491032397181243321200331022367061908239622,1400961865891750084465633453931906457913357092866274567,1075147476746760331226419650578026192267863632407880244737660498720272197218409474493038729625819982968072,8807608129509460633406830324155378444712656628800963906102060340575921784653981460978316661585692217223263497,8478221260739914251305007028296722318214002971553965616261400762591791180684182150586112495695115,1075146929833946595020740337065999662151216177683797998791484334656252790197755155981483649389633074214157,1075146929833856964442588956509081558439636112589581957586609182212565985145158613311851180835957026960655,7890584959409598561937321932518258310983023691287245426444367194704260684490892697575194434796057220558894352,5651749553597218607243670232480726388425011701101663684069046758569979663868977298585567252311294999275877653,126335341635981068237054648477308661371004033023091880397384654844510934012533270405821718,36666525482328886150163341348570981890814048755165028952187404769271330071,44866987882458292791203556962350360,173312846941681962812005175136582822676113790001942357267848021270075672740051591012013117532281909190613159204495376427679593760,69453588600573953168109098437391629181505346322874739429503039811177095808679112214785805256988144929,568963797081648111722702062992446009981684775970660584760160749600191503672313440922632765425522537772322,568963797081648111722702062992446009981684775970660584760160838814061333536276037896333843456785144460579,55769494337176739750996326915350789223497709834479029223233034275989501222,18418250380649432011517205115319593,15578148459308954308956952320292138,127619924280691027370098519374015411499,138898899244985975697796501861788835008602141995682540504626920211929752724850395941068306599962064176,38182514128550852567867413497122602098066492777447183355780641779889957918329423766454043120538597875682610623801,127615705311688316764977675767245092156,38182514085995975939713776090968820814410801975960495089621215394443793727979571238982034070874824858665228547389,34401264517302033945717974477583679,8478221253777267213504047140366524609281584801213193902842326142052285199760514182537443385914689,568963797081648111722702062992446009981684775970439890432114790440486852566647011596730306600285165958467,655096535529139733117121183338106719006743386552798467687049987611786776861515574307673834537663023174791935022970191,171958756179495750593039165057711601599856088545197944793157981954313992914163087904299019390624034560623940681860810573233632593,20991059103942352367314351203333935742169932683733650121526903051754057900323315750184550958546582175426815793122236791108950,568963797081648111722702062992446009981684775970439890432114790440482864152265101133546551709947077440855,6752628889271852178293979417832336399715244259123548711560067467483393435730224186369063249627483176626664794,127620736111928142815987862678451533148,10348591241187788976277780927380332439357633886,8478221253777267213505856833661346788918257526061800122916790174210203110357861505414829382415713,20991059122413396394880622495019931227668344253285579997266036019503967299193088048027393815315864677485081902916946725287268,55317535860915013044584279390882536841746082157731296290765532283122896627293013599316908504365228835694312535398,1034939117892732814148553736323752472673509309829642692653133171211638968946926305602080716135,1034939119167624134054383948055978030657144765185815055372462615546134364452312919498274485608,20991059103942352532468650096133480334953532237286715414626189781885924407019404218204511863880767842537093945507139811390828,8578357880238647214931389044550900055940024847592791567877913446594390247074215021064825644103021,46278255710274265647261163755455338350261301793354238917233657917530005513447431189177408216146170443414098596431786951161198,568963797081648116696541540774572797535917562414830650423565504576093550016871870864214323518417349490036,8478221253777267213504952207964180256141388266124432938285262951579591848226731116936076483212661,8478221260739914251314054168718886566671204854186775463155770829660876425257480788254908085286262,1034939117892732814148443254447500948335739910022376631389504370810769991315484607971986617721,2308629782568823608051042810886903964120443,2384865665212039372979733232161144105186685,195416880732117629594675019385845953918,4697654129345215395895447464599846818606595200745937432856043069757546901227968414200473182553036322009888127,568963797815901824352603284655379683953369180478125313854476657144296039988520106868168564207809854551428,85177721222003198161236052660002652298736190680110834828195209,1683021533214168923191971931486403465457469776497980602321771161664868033393752267407297976367320947895910040121780381613793950034373785197589911,1364940439485645318035960716123741286974707843825830028989742113248561566609669968942099183000,12688322754138878110547624127231260692378160489386236908208789807477998155827853994725694184983618976348762164536188034990903609993758653942052533715,10590214998895188257636882615923511889162366139425315257593234072465526713994714438763333674973393786536974136768914233594283990628520926808069223899,1548842962090925879331540138071538958149987822657786975924234594496320770225255757029578101828328105558840966854261048423051811071563718790854137,41979636580850028334515312877388323716499064602877056654950218602440693655343727354233168765864369815823514481798729781327358,3061352285695512774399758281420659425519837813139610584346879894404280557806568520631389537742046075701334632314084147508279800608255]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 17740093062629636805785626494544117476240686724537869560671730029770876988095374132188455402928862369644095014478780735940815229081746399557547623541885763390813187985334115136008427878326597809597423475391946451202041350942170228090975702985001622546809352548722399031094718333283079327974607957770042029819107583659122111751417400967238403232467181876684790207411252119190184482418399290782291712776093385193619877344769638626969408337278040402232045201845996847937005504653774873406249262361113282477018533258446233583276824287446823844047449346790878806749190723145124385623562737853790028648519710870187035543155663960027496209695902610815089473184203689193613235207534819979108382418210854232473111544166142137583226655141406580855798871293254539616823647609513020352982538524082016788822576880151574730993794609172202882334846698220212441053923441854052323289792228613955744965028792171953392410617441064205610038718404608757800237160980524517899711259722490118899401238576602500018706357016707079493336579462567421749974981901428950055018541904049288039351006921239883054419912741647496008084530834840274267720513534085462262007125780237504749190063242167063057030195426642492033980500383527096916583119644396675061775724676129740011211658313173583101114933158096993028834105196763848492448536649691871519973281845813561772182254676966547610033312004445464995805104502566400556130512717193715886036302672493638463860825847049173809665290877520006792846333034377357840033072794520195623637881703385795439723558064280902829065087955787238129641097106594507917716744251850186508178674948359685895143524472400481793078805660303258150331266387404625262477282357485219722037641599976934626120814226337789785440077760908827140205729067053332130324893982264147000513673281513784908174275498009731990848754219870255902869587447729875095726544116060792852158831266719604437005576983753404043059570629246235436368606471571583518490945335730158572339819315047581547884957209104205148706345752910072245013285104208683075049614307787090079347033102934530738152243972376362528747812166861766343373097552972711765512367928139080347263174684647216021028651992609831580236397476278875964567311449422789816191535052909168629620123109921422139676748484344763824768950915603017175596460823786505834368486507354198133894559468053277932942170303495536761793328306154912122986628778432287131460572013778784789752792001457933001754613287509373350373208083923662519247930907974996682653427281850368288960244610377748997683551050202320214003063281450009078948458138941378863839247268958659935417723873261581252900631236896660934904223722172906375884918618859253187179377836666130355966022910615839736981166767959580542759702183186261418617769338190200115037971588320366696443727093370812262398861895375912649083980538203673950698108999854809454460809244735018470874382310319137445261440694042879668645550158402149849148589767338650064373108122460661036939671291215527042304850360189091051599089632742476959036928736685604291212906555071474256901808746776996549602944647161560903330111482249688596122194218981528517442566615944770804915295415699409045452619028803110920574572010086615752764030234643822601784230726608487529174621562337932224312967445025799181207871132)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15421794621538114758557725763906136501955574908781868349924869350846381448335334684571,20991059103942352367314351203333935742169932683733650673666610794999160895103784732346587154635299949057740206124174695053213,1548867523698593416461753298823641569667202485271773489471057110667677781467527970356267848027697184980692845858059678173641004600228392495855537,1352756023290230632286827309484413981186778463779779746408374502091331654833555447517498423220,126335341539640236102104889457919070265925706278466698841594794314781865094443576942770149,568963797815901824354424677557688013046144323484066752308840152088274935504448634539893998619116943030256,63104914279987951304712036688807330632285016848423332944258878538545329907146997325868189587208970724755591817359102154419767001248726920378558000574457866870700031]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 380194342268495124200095492259760412160636500120937729112976747128441322284825395854063996461048448358470420663046693472627102135225544627699851818629056306686666663078391680551024100123568297652578306420839707926358451922151968575715674168190218403270895295436378069088339009932977025626638297060279629274805900301311691285636922723211984489656735204464262805662027985878422890120990514543956285751182734406331796149533574607732455580426042787478331447194090432064318539860929152383383464439335710880597560160764880999632020696728959388052744038086254659073377813367943436798818275525782198933272434094269516799470495233024861373833064595414085878272040669968667903878066254795787278623639866735627374150822585418056721285697929688120923674258970967579622122260763590917092937762987853148564976469496759001884795275692425767100297542986829169563907080125759037677762425452076328993634314458310722365336370425182201230671085906679794263418185884664710360497130225091143487224244393193052963107443271417255125599873143804690043363689949969452136699614341844360999079946371297956308799950464783841142787828580444606881054924228459801709649039325193544139096360189221415437802370058782853262956943316628682173368193731366844451268216206132329337456904092487538779877777056522298158329104145708594006794982980399449307040967589661111576545847913881532382947663355227198806046613681591011700482021974745220324761342454592014621113741140317235099267177489666889455847650492715933845971790667490184067101478834368123850017063425461583879907087369596535931121445788409880775836936902020302078885183608652656837486173465942601872310624137135341750829208767632699485280998579651797462981488848202088193105316451626711853939579290366267228733629674717928816466978203150094617376831630960968379434070452596097072808864445837669914308497514190515269722966499268805679803230736708250919036547164508531711224415542663246655339880400522160910067619775899302376762117408263438885039171200174047063573739818251699851956552260917252243731714002160976849555193001603417011381456946694138040763057600838081577483175091236315653744211414512218643324552021076554459228533235445366118830614292398400496290602696678329070066369500683016800653565429961036872992150061686908674356132557123374610774194669320731258731295877623117793997249640282589350262964966791043351401598485258116072121228920194770843962533513602006546374337667341070246521794599279172144567218265598376751089369818858219984289139801928469332704582957043008726918939005789426746043817547060657502228566711145079108647724303340420224511449042689300663838603055683436595499171253081242531326798728535105169792211546774770012863211484612357976085240130028468987089056996655456765734682370686599886966567785219539440)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15421794621538114758557725763906136507071009067195640893494062739184052767526794410166,15421794641440101518279880009922552335938509270822190298181419357403857126248432122109,1017794134198610727817029522469536364793309567803504903,126335341539640236102104889457919070224020069652811859541026036450276141060474616047319511,126335341539640236102104889457919070224020069652855424326083348927775893909505406216026609,568963797081648111722823509453649943714365215469916372689518457588359714376824513999433735145976385092095]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20630402114544685922163473990022265379972310343065383907610030229785934177358429069679729792937312804012462210951934130413029143883281671586818679713780752126893146192740951142270972176644079069968555505847986689332621288430202657482762185727171751247309836248479872262073148416503630859241803770399285019805872064188420760939879443048902647794908112890690561196838750723260302298516247383467066254906644404872137979563991765944119391301142533568836036941997728597607532925156191380683100388079211281302333625923255597229314941331237286490565845294843854874712658979534206085572407996228311909381891053438182182498974715908377673131190231810674879123871742323161683004335783934412023206506966026363810674859493405387438739209155739689932372519079469210398707534568161624221486350562615527223054645732457224944553017579097971287069363518892150378677714278944318088190184804518355211045857550016115368515470660699165506081675152014625351285829245602275194627694244790675295432398425664638639517577768052689717957175742475380577895999230741592109345974332817908404696442352881211568781435926372715998918246636647873688869370191492038799287657486636106812403960256404570151607283173205778923646392320316109554637895912185909576683239174870148432672875286088986248706404334318696911559974917744195579885929219704109666816291842913572694601229827233786772466797721942885544609056524325558315629324801846554641926126447783157989406105064866790645430734587369954724938643009782356950509045637058707301386918962115430084277802021921556015973740319489247327175454255493634220666903387916311939758672411158564567411555612254566997181076796385783017198724860058038205982316925573535784204184993169838207341230172606885282109578073584441763420337402691534306674135058074036341970383199927307356662725080223442280499208773128336920858670907576545976317304832474984675787670905395393019918865133178641191247951670128460834692576382054878276601909862774137946365547599261374371471629870093152416265045127538915765155023401196032438797441412458548339521075134089514707525162980504465466286400582352969070716640726450139650562489013554077488359276470836903835856720646172876220859195940199900639247874624797585946482111221683960462075890651552432638872993398923405334112557745313108759130637469150381519279667734049345456242073681171680555094864392567504047532516397867222235855988267334927495850981006909507351377738228005310302268882540546053116187638318575027844651126966966318987349656317121482399760070708092646080297759330721088231081541945556623466054409764044500961012475671073112732615211623272035522730359897134407421800754395571444737394962639143415884038105401022088087657555800450167523343812329424801712036037161712531101560980702637795295389433387721022253507438841269)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1882543288761976899238003633289323303461373890232161634087744073958631876623186574]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 143 s21 14848 (Replay.Compact.unpack 143 14848 367652478651798950041456962896810553293454300263211791925539196364162955837859123617854846806525015546008771048568499640676193484728376298903844373785200961892998125030897980458835411033865241139952193033396610365496505609455074502311830526688712807617328495529508735725193292887606273235412499894361989037443157564042657461187826148152503237347415114198549568398882994768197353539267680170890913513347581660937675327837650397169103287491510113466029068688172708458790462246198210047689715371239219625215856087317521406047076857581656160298619664890404875939219262521966781587530313459273628963069246385408152722542890459295148889076728370707432100680163003510413805776238302198299835624808306015775636565335257860663767339878057913449694369809210061020431273407734488)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398010165657893303585629083343252312276712183428945281032 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 14990
  rw [show get s22 14990 = 32566525367594646634398010165657893303585629083343252312276712183428945281032 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398010165657893303585629083343252312276712183428945281032)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398010165657893303585629083343252312276712183428945281032 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398010165657893303585629083343252312276712183428945281032 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=73 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
