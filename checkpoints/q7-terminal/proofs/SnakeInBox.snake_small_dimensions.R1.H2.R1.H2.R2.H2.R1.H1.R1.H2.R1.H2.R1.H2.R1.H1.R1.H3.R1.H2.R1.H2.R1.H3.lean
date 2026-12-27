import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4227333)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 4260111)))) (.fork (.fork (leaf 44531361898505) (leaf 79720028971023)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 17044108140551)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 31339772583959)))) (.fork (.fork (leaf 48934106112023) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 4342045) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4210975) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4309287)) (.fork (leaf 4358439) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))) (.fork (.fork (leaf 4243755) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 61026049810447)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 4210991) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 64324987412501)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 34638710399003)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511814693861076803650) (.fork (leaf 51132995575877) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (leaf 807196751205662003570263212038)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 831958574674898568059919368264)))) (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 50033618231379) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 117104230211669)) (.fork (leaf 64327403610181) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625522710))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865689) (leaf 851768033450251791294591041608)) (.fork (leaf 4342105) (.fork (leaf 51133398278171) (leaf 51133398212635)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 69825364451415))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801482793059)))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410734484999132217384)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4358505) (.fork (leaf 4391273) (leaf 61030211084387))))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 62129722695761) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 65428660183091))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 69827109511283)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440295481)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 70927023841403) (leaf 68727732084845)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 74225961426947)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4571525) (leaf 78624276406403)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 970595771292620742025836265480) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 131405532487823) (leaf 79724190703633))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4522389) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703))))) (.fork (.fork (.fork (leaf 120407060602907) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 123705863954577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454609)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (leaf 4489633) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 101717107876007) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4571559)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4489645) (leaf 4571565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 103916265447573) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 101717107728439) (.fork (leaf 135801968418983) (leaf 135801968320567))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 136905775063223)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)) (.fork (leaf 4571577) (.fork (leaf 139100905971885) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 4473285)))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 128107668906183) (leaf 128107668906181))) (.fork (.fork (leaf 119310502109321) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 123709085556937)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709)))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))))) (.fork (.fork (.fork (leaf 4407775) (leaf 141302345490649)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490593) (leaf 123709890961617)))) (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455153417153937504)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404873) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 1223161534459014884902752075886)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4588015) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4522487)) (.fork (leaf 4555255) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (leaf 99515533533201) (leaf 117107719839761)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000991215671)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 548875))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 10201751576) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 16107331696)) (.fork (leaf 16644202616) (leaf 16912638076))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 136349643374616)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 548899) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816)))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16643981379)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3940363) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 2629779)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22482714648)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25703940120)))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 30669996056) (leaf 30938431512)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3088419) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915)))) (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 18322096168)))) (.fork (.fork (leaf 18858967080) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 23019716648))))) (.fork (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 25569853480) (.fork (leaf 28925296680) (leaf 30670127144)))) (.fork (.fork (leaf 30938562600) (leaf 31072780328)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159788072) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 28522692654) (leaf 30670176302)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 21543419956)))) (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25704169524) (.fork (leaf 28522741812) (leaf 28925394996)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 18859081782) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 29328064566)))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31609765942) (.fork (leaf 32280854582) (leaf 33354596406)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 42 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159902774) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3481667) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169923) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 21543583816) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30938824776))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34160050248) (.fork (leaf 21543616588) (leaf 24764842060)))) (.fork (.fork (leaf 28522938444) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 18322407502) (leaf 20335673422)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 28522954830) (leaf 30938873934)))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 25301778516) (leaf 28523003988)) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 34160148564) (leaf 21543698518)) (.fork (leaf 30670504022) (.fork (leaf 30938939478) (leaf 32281116758)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 25302007920)))) (.fork (.fork (leaf 28523233392) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 33355071600))))) (.fork (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 20336017528)))) (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 28925952120)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 30670782584)) (.fork (leaf 30939218040) (.fork (leaf 31073435768) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 28523331708) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4227333)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 4260111)))) (.fork (.fork (leaf 44531361898505) (leaf 79720028971023)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 17044108140551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 31339772583959)))) (.fork (.fork (leaf 48934106112023) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 4342045) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4210975) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4309287)) (.fork (leaf 4358439) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))) (.fork (.fork (leaf 4243755) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 61026049810447)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 4210991) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 64324987412501))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 34638710399003)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511814693861076803650) (.fork (leaf 51132995575877) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (leaf 807196751205662003570263212038)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 831958574674898568059919368264)))) (.fork (.fork (leaf 4309329) (leaf 4342097)) (.fork (leaf 50033618231379) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 117104230211669)) (.fork (leaf 64327403610181) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625522710))))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865689) (leaf 851768033450251791294591041608)) (.fork (leaf 4342105) (.fork (leaf 51133398278171) (leaf 51133398212635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 69825364451415))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801482793059)))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410734484999132217384)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4358505) (.fork (leaf 4391273) (leaf 61030211084387))))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 62129722695761) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 65428660183091))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 69827109511283)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440295481)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 70927023841403) (leaf 68727732084845)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 74225961426947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4571525) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4473223)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 970595771292620742025836265480) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 111610833232003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 131405532487823) (leaf 79724190703633))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4522389) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703))))) (.fork (.fork (.fork (leaf 120407060602907) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 123705863954577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454609)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (leaf 4489633) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 101717107876007) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4571559)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4489645) (leaf 4571565)))))) (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 103916265447573) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 101717107728439) (.fork (leaf 135801968418983) (leaf 135801968320567))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 136905775063223)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)) (.fork (leaf 4571577) (.fork (leaf 139100905971885) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 4473285)))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 128107668906183) (leaf 128107668906181))) (.fork (.fork (leaf 119310502109321) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 131405532717255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 123709085556937)))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))))) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709)))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))))) (.fork (.fork (.fork (leaf 4407775) (leaf 141302345490649)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490593) (leaf 123709890961617)))) (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455153417153937504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404873) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 1223161534459014884902752075886)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4588015) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4522487)) (.fork (leaf 4555255) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))))) (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768245) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (leaf 99515533533201) (leaf 117107719839761)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000991215671)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 548875))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 10201751576) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 16107331696)) (.fork (leaf 16644202616) (leaf 16912638076))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 548899) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816)))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16643981379)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3940363) (leaf 3940491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 2629779)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22482714648)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25703940120)))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 30669996056) (leaf 30938431512)))))) (.fork (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3088419) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915)))) (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 18322096168)))) (.fork (.fork (leaf 18858967080) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 23019716648))))) (.fork (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 25569853480) (.fork (leaf 28925296680) (leaf 30670127144)))) (.fork (.fork (leaf 30938562600) (leaf 31072780328)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616)))))) (.fork (.fork (.fork (.fork (leaf 34159788072) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 28522692654) (leaf 30670176302)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 21543419956)))) (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25704169524) (.fork (leaf 28522741812) (leaf 28925394996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 18859081782) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 29328064566)))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31609765942) (.fork (leaf 32280854582) (leaf 33354596406)))))) (.fork (.fork (.fork (.fork (leaf 34159902774) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3481667) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169923) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 21543583816) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30938824776))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34160050248) (.fork (leaf 21543616588) (leaf 24764842060)))) (.fork (.fork (leaf 28522938444) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 18322407502) (leaf 20335673422)))))) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 28522954830) (leaf 30938873934)))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 25301778516) (leaf 28523003988)) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 34160148564) (leaf 21543698518)) (.fork (leaf 30670504022) (.fork (leaf 30938939478) (leaf 32281116758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 25302007920)))) (.fork (.fork (leaf 28523233392) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 33355071600))))) (.fork (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 20336017528)))) (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 28925952120)))))) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 30670782584)) (.fork (leaf 30939218040) (.fork (leaf 31073435768) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 28523331708) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,513829190448619188720340998,29856974738307892275596510602104840,244597423605448176702958263867608043538,200727545178449032575217684647669960733,3644649027684030516660369002526,186104251986542214890497141950568992799,186104251986539797038821883895200616481,204715715923834479875035254791665913892,180786690887054981592196098807461842981,22717804197570936019325552790081575,38944762041267400733681391961641006,30830520495764038548345119040770100,206045106109574001498458168018311352373,24502874215652749248897149037776950,2341300876828104719811335405163223560130615,180786690887057399296261375476134842425,4536095224758256227553485590586,32886730854116157514563312765433374896712696565822,25151990491887668129870123727786049,40161567950068951842328705229721669,334986226631124635566015799560618381382,1677031144117924932322231948591496663109703,1644360053834124851059899494347431228936264,13470597561010530488816491844017154292746227785,38944762046103104174287087970193484,22717804196366732980586534314741841,22068687851214777970012097658523733,204715716399240931661029344854877540439,180781498580256658232740009300354928729,43567269502090665129625028923592795,142012026978,3169205089899514502266808701027,334986226631124635566015735788138664036,140940972133,145237708902,3644650234838908657026756776039,281815159004971260743622292214492958825,3644650234838908665822849798250,337644682622678749505226878858565652589,24989711405599679413259709092335727,147387617392,42269670743487100654289191162679413,29856974738307892383682901658996854,2951377208353343733151826251896,146314006657,139865002114,149533528195,136650199173,164839849635700853642928729359142359174,310729357443093595971653769,3347527697054309484932488564874,304676315621011081083162763,272040336582231908244263052,146311647374,146312695951,334985983202574757716887362800646361232,281811264772426257750606996552715341970,139864215699,3644632100508856551023087980694,24990355211791360266338923818127511,127618220568120133571553620140967596184,42918648374063510722972253082226842,3288099320137791868688260272283,3288099321908733349556975440028,281709381577642519368962205,30506011848043778176203174583111839,3268289863133344097525284802720,304675872088281061843701921,217629079942496937877180578,127620898083948465904200173365804929188,47375869029320258097317,34388352219162156208305,303083537579696611855188474320744878258,1393956765137815488747451103605635253276853,212692057929625910616795628322530791607,2206991148294064896001969964121238533673771585601999573179,3169281252668872079474821173440,25962752021863400093065536457969861,25962752094399687139706235322405062,25962722379003041012121121044599051,34401264525765547754731697400451351,26936109646286007343011323707789592,220668399459944399538034935507264639259,43162096766047774152942870219264284,24989711368122979023220606944547102,2308641084901010426155525582032168899842342,751328401830199965595201289394025873053751355124289852,220668398865760987745790957904384790846,43242750948432238402841872903016768,40242836255903469238386607994999154,29858083935000943687662457752916340,30830530399284353119650688324735349,41216362200273177273388948142854520,281816538773338266188432059822844940665,3038611507486391556372816681426266674431984058533087158531400189056200066602668411,2994147345218749876948515498935342166059345092260840260017764330562705010406756733,2860754858417550339448436982217086588984349446897742844866918580620295426590413182,28291976046102955782763693347179109367644703399905980135935848731232495573767209652607,28291976046102955782760402338064466955560393461540865434925883259501228414040512434560,25802931524320237244475274207734683475708605640673383402596959931432264942059128394113,3723878398533908730527130325380,1742373338559495512965968680212616543474055,4575694797429831507103958143376,41216362196644038415075866221908370,8378060198302467063055217406730556575944063584513599270377288668193477196455448622846195469422996,4912455596463784758257670164886,2911758289621937579575088451991,180786691213871151963536491380830638489,38944732330706458046701973692387738,38944762046103104066176506045403548,337644439194159096572332202881644892573,311059879228909325849004238567654429086,244597424051106590845695162835050860960,34887794776707811614253449079099810,244597423595537402833829644264231375267,244597423605431251003163465779297948069,25962752089563983807211123655053735,7405832655303098032860190200639126858159774909499028279721,4536095224758220198756466626986,281815158995077412869076037362729095595,42594189297145527381072347183255981,281815565128544398711162796566763540911,35374632025900666463176820036080049,2504646385162247045344412018594736892187060,365496502101950834484276111959479594519132984173781549600650021938769856860597,4575714140242945341170752360886,4912455596463820795857493037495,244587769029903480873579303445681705402,329669314529129430118844100839923421628,29856974723800339286011030179058109,244588337076025290608459886472533021118,4127983483030738782163997842152167052530536159078513177714742380002896717369872831,329669314529127012267078770800868200896,6147417493274073930853086101038109841959578961566107299030551958688198,8378060198302467063055217407054143411480173292666179922391789331096561602342143032615316251775433,44542568424457712653901311507501515,200727545010123037155373195676716569036,206045106198739534249954757431967027662,40242836246231324181125711494943184,957920064979232636976704988630423006101575012922626515,212692057454248473050364196373801210325,41945152189828673927506035142103512,367305753496234534901098812276283491661200904137864108205374416976165523198425,37321971173552990790660860997407197,999813279286761791826310117152228161210990778504024544,22068856281173538404475320331014626,3268289863133308068728265839075,30506011848044368562085525836173796,1393942804024633169467714405698650355012071,34400779250852148744550678072136169,101031713531268881230498279541862830570,200727545010068633427437175704557556204,4068697933341232890107129497827718843709661926929705208926540096990845194994225646,30830530399284353119650679734309360,305741587804222453912633502745214980594,124841793211819168067646354211843345971347096831128721138097629485544329145621074468704757,319032975336057515630781027820275503606,2911758290802529200292499755511,2373977959347879584934389398718513078211066,952905618907029292435490987557516206674431]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 575719308941246665830477916215770157837985242472020791092496145453492466389707501693036016688900961550064562326977073207742305901159668971147366247151177988015646148204913336250645658164992371409370371533358242064319559815847286116740524544633841787138757781526105976271556756018063673213305860897111351588300262657881104402108832460132137382939292058660135140233425827408589976111961046260073035944396963542863999619094606265653233938357058430605252725221473075964741515023495938830215453030368620070567826901822422782799162091273267463748121456192371869061807126417015739540583129750367864856951033467486743884084510956649020355502431763003264796465379899538493908313978606131694392517477651995756924622302511941343565379058983042535516598477102716863559137055330314029619403296595446162295489057504446295917532985007930027724694131227423464780433190883813269423883976089323228872267673309933850706982064185604774165212010276623657130639098140583319331097201472629276210641419521662402836900376489615498670010969264912056555996423408703048853777140357683917725347987586493075991965172685539118524063542142013343945789689205878055842215694189117803365633223965275057637789435632469813800777789301847644049384991097476035833856217216528532774443037398376960204328109982555218368744221592998067033906212171947094889488612411496558685118886870812261570396339915767355754995653482878521227429242144383296008454662068982782925971981966337271017945564088098355728955472116873050856366501302104974772375198828585450176491256994373613546803116596321164247916746610480535723231808526563834027650568351784351005063106339529084400967348316288206171877331685781310839591602578470034563787955781406437720603452075397309839821660777406536491895735011418481279360219359018649876752207040767442665342308692041798629065722581604074332938830538866003158932949600386487110344452927471871091354998081334713669662385635643966409478961347273685770997343145952609495219381903909418505575828117186368129325324665143665024714089127234663491036768390551557499779341527948367513376481488175020344705104374236444882878062077005706065545836684188725283728938822879570795446245370697307933986466593901048268705982931390339396899660669305160230925291927708817396278123569360078549748397651134866346461417094690770004167700675410283794284159587656522264156261264858348654530241994156637656898018654454521857536861333043924940540084576117423223713119880143515501797972586875680633234384247232459725731155592304215601438215381660227157762126863297254626997919832172695384269597004806083828845620195004309070478471881902921618454463758079073361947915575507244757649248357686091460913407173264990546773134753722376445966253586537738095932006299563509336240916075858873666774702026155078610333743586819508661306307327859913299855952297707212920460672581201730253786371665316079340687684776561520245840073987753088231431918609219699564020121628971154001573345868323401960131720773423513677029084976223142077875747070831766535986870880876952092256589414498895977181440082967237561655411008719430997262074018109821746484488200513852565005342232703787783130637501964909768924468153066449374677771190473391588755597115725233895865981282110075515106048359373429666363406136055545035028959884073136641409723339912807859725463160874894284384383185138962675692914215531358884565129075529404728425298197612602075748992455472174403762054258140853950748832435609056418383747829483773584975332932207106495596152325887511103098649160152856639510496102002344572942695764298535288616594878895360820214151231300177300722508867267397979376392145445612979415816812250438970843526391475796940519635944270)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [204715715824799277322554708348766392832,8378011304960940064257451620205166647029202396411152253182105868069031682962069042138770431316484,5031294213457524220588436394501,1481023850745307100354381416260042962178567,38944454997077333451023074685096456,1644360053834124834132871930343372253205001,289791419692923541869961864077247123979,9024291642030057446547504647810871814710634869533399061006,30506011848043778158188776342065682,206045106109543777467506061348937241108,25962752096817538833002882751959575,42837340469862738669863241236419100,43486615319706200879726026239840800,4061287239630368194353795621022998276592064563100024620127889571014088827582583333,45110475893359959425771834543510055,45434994447018386152554990564086312,138791064105,138791326250,138792374827,138791195180,138790801966,138791850543,138791981616,138792112689,138792243762,138793685555,41944676733798531495709248820711988,41944914447302065171209562179834421,139867361846,139865788984,139867099705,42269195287456958222492404841288250,5159862238438462143571863867963,145237447228,145239020093,145236922942,145238626879,145238757952,145238889025,145239282242,145239806531,4009412383651726998050261153503270634888787694780897240138337813978793672618578500,146310599238,146312434247,4039055158496479944078695325665494739299224810855301224532438955484819433806402120,140937826890,140940448331,142011306572,142013403725,142014452302,42918232394773811676058716882440783,42918707850803954107855503203832400,143085310545,143087145554,143085048403,143086752342,143086948951,143087014488,143087276633,143087407706,143087538779,43242988661935772078342186262139484,144160363102,147385389663,147386438240,147384996449,147386045026,147385913955,148457951846,148461097575,148458738280,148459786857,148459917930,4098340708185985836135563669989942948120099043004109193320641238496870956182049387,149531693676,149534315117,150606156398,150605435503,150606221936,150605959793,150606746228,4157626257875491728192432014314391156940973275152917162108843521508922478557696629,4157626257875815268946206680550226615925985190341837569408718280908672551443010166,41864200768830801872999792976761463,42269848960903835281478738002481784,42594367514562262008261894023058041,43243404621879115461828206064210554,43567923175537542188611362084786811,42270086674409139736314939791774332,43243642335384419916664407853503101,41945587930209488362755018442871422,8762595218031459531729811590746751,43487764142570948211683791339721344,44217594224227918884573400583508609,44542112777886345611356556604084866,45515668438861625791706024665813635,44542132587345121000604190248211076,44461379309302662587322272380752517,19148456740462739700920832449974918,45516064608692549449367529447625351,37191878787283050467977,25963197756440607443559670334100106,40242836246231619887554211526120075,365496502101898178338441833366130635505291148957622102052949747383142701372044,37159692081219635016118158491751053,28291976046103176733013186601495436769572344043728650350493754649727218487639654568590,28291976046103176733013186199760925704824775158238127265203104019176470041941445743247,37159692081219339868212979138925201,29857420399139886651724736125899410,3169281252668908119266956415635,3169281252668872081673844429460,2614616411533125862831633339029,3723878398533908730527935632022,3723878398533872701730916668055,3723878398533908756916214698648,5070913132336882697309108834969,3723869935610413541557664486042,3763492480381300689683561190043,3644650234838872628229737812636,2674044787859293618926168248989,4753961791930654664802058637982,4753999269073784576075503768223,3327718239459457803828834079392,4912455596463784758257938600609,29856974740725743914825768683082402,3307908780684068547398021354147,216680227991626147811965585191812043428,4991683760158784831759117456037,4991683760158820860556136420006,4357848780225334956892925727399,3723878398533908756920509665960,216680227991626146631373964474400740009,3347527697054273456135469601450,5031297842006212819711761978027,3446541139975180761164048896684,3882383085170482968103345066669,4991675297235325671585865274030,4991683760158820886948710453935,4991683760158820886948711502512,3565412399737351657696087249585,4575694797429831507103957062322,215350837716757361802056456785755214515,215350837716757361801984392577199215284,3565402728330794740662689600181,3288099321908733349558586053302,3288099321908679299764377227959,4555904683533645479585176228537,3565412400770423369019350586042,4753999269073820613670764810939,4575714142308998702819847901884,4575714142308980677426222142141,4753999269073820613668615754430,4912455596463820795851050586815,4912437462133768681051288769216,4892646137688395506226247963329,4971874301531059630702224675522,280485769175771770241790212776003834563,4971874301383395579727426818756,4892646137836059539611008307909,4892646137836059539611007259334,4734189810298395324043813130951,3565412400770423373417397097160,3684259480983130226464554357449,3406956073380423191238185063114,3169281252668908119269104423627,3644650234838908665829293298380,3644650234838908665829292249805,3307908780684086572791647113934,4555904683533591429792578015951,4555904683533645479586786841296,4476666848432160529054062219986,3644649025913053013600563106515,26936159182022499016046890506031828,281816538773338265745710202053815702229,29856974740725743464459209144701654,305742966938750860027394045238614332119,25962722379003041012127721604518616,29856964829951874714095794441851609,12332962937225450169641896680100570,4555904684271605314527447880411,40242836246231324739633639013782236,37321971167507623768632019378082525,41216391921713714539212265485669086,34401264525766285732600836907078367,40891843652658051479112226904380128,40891873368057206489992163032306401,40891873368057206489992155247579874,29856964829951874786206165306413796,244597423605431251003163463579737821925,1022712426550594123908107593634538990659137981108054484394612082500705731706192992455633703654,116933601584033242607104381085009596091044570010344,30506011848043777960030392737829609,30506011848043777960030395153748714,30506011848044368562144912617509612,244588337076032549033840486641332392685,2896650335649181557428597256690425469670178,281815240302981611722361493741374804771,30506011848043778176203183173145382,29856964820279139505146324918506280,38944454997077481061004461380473641,303082807254490927556011996220332708662,46605715498196597612834562810770213808613860945503738028364629,28383405304285924075424787124482482270428841620242730998116493383025398686,2341300877963929563555027906908830953804703,281815158995077412869040008558193939360,30506011845625926320801142173078433,133601612976599390349296421338044175273,522114313531014012683999548056086638472609997410124584713568529033581451620634951561033784277573172107745784173728687,244588336937369961579110928389862036401,37321971167508361692587715123876786,372202987712335879953086845153663128499,22068687928581750510445708561355702,303081509150559687834363741892660958135,343615741612568160409747186292697928633,29856974740727514964384231824331708,1862167348761152627091765678486926324241341,32845106246875720846716123280242064474122441635298246449852296879910069794734871188415,147926982200271610186573905448066305797323578312225033549104363090690330618364358447810349586927096771,91714892801540740355956259979051239932860737852359,265862395022569459069324686621476656073,265862395022569459364706811967606887370,1481023850745307100354381416260042961982411,30506011840787713996911619969029068,2308629782568823610469485178274284269999053,303082807244587407241764982834264806351,37321812696675042520708286523020241,303081428020921273522829946884962128850,36997413005813602061590891610772436,30830530399283615249872336041448406,37484250257423127868046414793085911,37321812696675042628810070742701017,96427563187681249660379117067344543429179911622976408907060190,372203474579307724337596985681841820640,3288214172222996153545508918241,3479275619725248328983523385117586881175983075,244591987919657472651178308204752180196,40242836246231324307301269732037605,38944762046103104066194100110496743,212690516020836410021178806148493480936,33330773469932153114445987350705506991565885067311706114311077480755509473960452985836,4061289051753226071192240768416966457780253223783286511816564011352077494049608686,106066052055253374378616006709090222466923001871917217854329840,34059274304516801516040785565764326581556787631956258434780507134407598580912406172658,253903155390880393487528392235268412403,38944762046103104012139907586724852,1677031144686099795064038543006562897466358,229802647742671882868630994404745143769785528864268418760667269953139626841079,25962752094399687139712835882324984,2341280274929994897358997897899396608463865,10544838503803423418001515750452504342853194481868213588987,47489730784389755428764708477130816626706307738920479717562777798106158079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 229778804650866475752015558245614939563169605802963029725553990604658437536760296685779051453151881024461776126059658035514786510342941052459096610624200776431914273664624952238942739456713230695151361716735640646184524949516152400151021072225911343946001185217533088085635799422881355913793127302364403564048391038964416682773471586396807798492844343530215291832132568634264207922699890767203611940389058438867268670681901184938353494721022964498569869732141304134788445653646137616256791541785907652453196205280574409510523899869516510675204983312961350239997088776512436726531709784830215671821437294912864141510426627994776582504801976471596543798904396346057705515406554457468423165853074867501382215408749019006745534644527475990083649467843305319257766319691175308410638466309635963309655514343214226947363880073666908317513380200046979015201046034247034093687175362938340878907898057207310587690053286822632007664075792671797933251251179086688227686456953268525333497504244245649747780575270302826652798392810781093766152203306184529037516700293574479082584600820083435271261510478214754465944341759471536020763960098160900190350239143147674783959167847701175092962022066317774542021975740352207167790255907736420620262337188777102364827023595928503307666052893866059565665710700956430662203227681783791638818799791356461701855084188332707308554934722693154020028274139795569325700472107980906364114475911176199050924253979765267011414080801072668174741294359533203120149988102733785734915750017808498673158628975165787376640112108359771656006847824413090689058318159495700225459991685244772582173714281727348510498297112231437425582393148053624483047257621907966516927166277849782537575174516368113867348584606261523748008181728708541712604323374252501967541554171308585841082305830146001787789673238782116147996639679155364557829672435538030174456810332010633336436827665086882578601402424898253348397036725231150151815671560269808448269145530213083980956710061307982364620467615578144398455329675283960697013614426153075313312231077994019269523146699293289967027740485334003918403757301655608576925666662215792334469107482408286140801858619187979617464576752930940963718204611701005241155943951148942676012753666931026309271881410063416628909574856559158623673068572529250963239757374471996409337155007747738444987329939361321339782221924604298898963063010466800461025447526545781052197711781252250753227098933213205442101199489485506306490456801265732852692362258518394027374423108486672142102631944080213337370973900359457891785087319113708272522870561571730325548532215585403901930346660156224411063415587719236123889434177496322639349814446191091290800254821753183862538878467713475629280736749587773513641907480751608354834506765447997168241525076697007275963510692011523472433973028731500920965004671941422636493053599745006651875225418268164498541703941678079764891735149597253802978369939663168187209989176460086219892966668463712615226999745809732538371569024073116449387390316916578858115243731821645300528787312610661444527904512809439057669547335052099056664078399599790463273345651226280078898840476813228746056494315426566289917035165166082945416053292538070429112731355186141916839619591172123657975168195970674174596847763033267843547099915819030290816830446940454386695640305833391271672410367660327324731501788652140039117160594306874808098079884877018657730186615604209070586403212904562329471211798206502720309623833992385047934276616790168921142190451175405492957206511164655147436277612558391462361750377652316542010475249766209517165011583711321847878648443117347121008920940943099594578913928769327839713459028468581957261778315224971096400446705242430658127676319472857907977540338410663909066422785171773715787655118293172591678899849332503669395989204466718439076237874201682820180370517195951846109484503942146559436807314597516479001909803974745153312330093227239017754031630098441361538872822601892986)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3644650234838800511252675728392,30830530399283615249887734573470751,1022704966155442588902698477788496987521859185846414731039814192917644344740483629462042743920,1022705463478775346755499740633360715176165859495343942806665518453733636333248375519864984698,25962752021863695313050305719440509,38944762046106646003185838929745025,10544838505996790878585371873455051089480949450164382471310,8141604095638547892120304075643675190909192072249525736596,3211666673355196804509224523548354820213675158,34059274304516028237363922999309131220727934314669232435365676670974875007158038598808,150115300918572582566150662161460866791389708731290548744428802868103759608035574829571662097070724249,40891873368057206489985562741314714,26286993318060046824709804441834653,36997412994932088985341109347816620,3288099320875715681430851163309,43486476661956663344217073532376238,41216391921715633288841700593538224,37322139533397595678552304642299058,281816538684205374434173162794622653620,34238985495089327422093531833013429,37159860451945310204367207345001655,281815159004971260741442338887001478329,40080557161152999676429188917990587,38944732330706457938591391767598268,30830530399282434370021246505751741,303084186616800300898129499820508058814,372204042546194121397460360335843202241,372203474559489802933572223882201470147,37322139518890485843187749662102729,281815159173344405303593612030386640106,69453588592433269111480346103816419547317484655517984126286246152368113673121564500484622374314480877,303082807254484882779267842521732224250,253903155390880393044860577660962051438,29856974740725743986881163159967089,303082807254493345407687254275701085554,40891873368057206490011954241607027,269408099156990343750078204944663368059641247310124404,7405832655303098032860191660972618321080153553078332102005,4575714142308980684023291909495,303082807254493345407579024947864147320,353595011675925481313622101479824364921,25962752096817538850999688806536572,37321971167507623768772758745552325,2373973971095984761285114265297955621311942,365496502101950834484398711602748865627801651935953574335339521068544545035725,273045696265684198313541539896917558892814691082747463833365478082275615004280461965432271,229802647729195210989782606923609900132139827876025269386086306984848028898769,2918332036073958453217871385927123748328914,882052314252975424582828020148779294509646996584400318874365531605,1229744545124946596381906224432115727077771435238557497226329139221360977196551503482761599255718109156822,82526759821012940062119534052488176591211674447374111979980083640148996912100197963408255701734269441026294322648,38944762046103104048166506657519066,1882543290197567168428299115918212301882489459326575040533910633242543559323194848,212690516020829156466243086382749717985,41216391921714895419063365491627490,229802647729195210989782606923609900143031522316875785292480147124152187786724,2562387610757236935655642038399966137345814668880669665455322132689657455113323176673789458371264358704115226570867709439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 400107821400903646487344771761240058994688552484631743523250772946073153214073285748269627078345585325109051426852397817601095457213939136518655883696116934448463182074041083270287474711656754467983923070429206724806970687102270105787962544364230669706952428484511410758759202173763386150054831603425624293927807193305693242069487575069566081977028907747801619240848668787057851275853615925164173466399053703382993636499718266793362639493105697220346986234404131491134479696698506442865983609628757613572657422990966255246464292809898617733430472790839657296804603052973762091045679686895925795677799707243047834579718148236951450139131489712394591933647938996134174822771768139055515608445059143253321744510415152294731353107607621326870508185439416741057469652241107856272647817952746126315464806038115278956739038650673527020085636790114552091971539019496429277276081558676377912090800010484513941825569505026174624513551580655810410366845168271154729011787737079044907562353175988503086892266585528752913742878509633192709974385077711386550222354475507827583907745765052384393331604762147741536920531885840738705618543606336819192877942590177630598477196139459346944471924988417693405478358416093895575345911140444220157468817042482273900999546801828183982056719126793155229837120040609673075324228234601816484026604738116091005904715622906719271460423841204969837623261631229811846492442292101205460066510753513383645227327393537782229486796450446886002912591111071740752543421483217881814822141216319529429996537760455922251815160729157507128684817503571046020740320407487807970537724288178900303394195228170107629954580420980661781343083292536898551440204446908340066963627595365571003613606016860342692115561453875535858654744479318882792078880937136639599817400705268596421449727533471527850752901165786774554722249198989730650270967622394152541675904205547958081854980687860568996587525368043710784404543244616676600256053518487224047914598794733913859699154563510988367430565149366226371754126275181938272395647806028714349153133117959276585432387247085907430948758630831834271816296304474911422832541435870639055630180483068284953101979414502432412729853155613743679187991701621936329985137656969837825127175528950991061109970477451909615310628890382804359666027033333229594230060397203056816988783263510030300327592788295708862253274477916156966821312507044162074830520346949157067126467554794056250890225465859727935961643056937392049995773874781424209284505236981567629694074852038736901511807914614354308977150033390630849288509293209024375617644105215785111303464043234583357842809922919148745352828096063666258196671886825516207145824961398533193578951405966682101874448386863809160387356719877724608897004002857897826929186411652374784309360255856122420115618853114117687263416750169474503180383037321420958893807074796503635077788024420640657190424667292222607894619330339533849966094831950819634427583616205014671955690679015922427457995560530755568962126367578619227304210578024769557090121066687090689136828256953256521267826262559576)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840789780032247875438810634,303082807244587407241764982818158679564,30506011840789780518643240049317389,4555925234239507208155616024079,36997412993724048717548217946084881,41216391921713714629284258033079826,41216391921714895220887385137387028,212690516020836418285482280756957943317,134470283546630348015702813886870229444198434117183,34401432955729326045929113350575691,40242836246230734317731287641003602,40242836246231324307301269463537235,3049094187148236516265884678856758157973076,253903155380974455616898176337311635029,30830520495764334128664042811561558,40242836260739172444787531461334617,40242806545342526317202417183528538,185633188486149531933242856498124092229424424326753,11330096293040006539402480719477573655202961001,26449272401930183902095358774318698,38944762012252443247225932884711019,15421794621538114623728369930789255656851436190114108329380165296662727595975931696748,19148842992262549350840910433326702,446096283949101959950210673,2989205819798077798507227785252851453859442,236968727547448260767086522290024252662352056466834517009813837431,343615741612568149783125404800753407609,159521477319078196647846131822777865852,180791640716103037802978328794078910082,180786690877151461277913056608269047429,25962128096455789640779783964759692,285803329829580036330057194135986017934,303083537579696609788990885333387449999,40891873363220765341772897511544466,150114232925054622475426565519695371969486513313380027677784107473399705501511931375720910159797065366,29856945013239396436858044321011351,150114232925054622110998291578302653495916800800057698547802081499151381825761667686643498156204529305,204715715923878005484186006542571312794,25962752096817538851017280993007260,212686865177196978851373818865549481629,200727545634048443732645679314963469983,993845963730354090201080174089524756296421469681981088,303083537579696611560004540344373089953,25962752096817538850997489246410403,40242687689799242252957645939316389,30506011845625926573000522282571431,76562253588659194620176958774005084380834768150653533043244968612699103240315880271817733566701344426,30506011845625926572996116450416300,35374384433056663080426609337603759,29856974738307892383735677410907825,34400957516636542958292661924271794,76562253588659194620176958774005084380834768690127886042469471789147097767335438088189115944291899060,5376669747222366430526077596819574417233351828752003956917662807832700130536392486906421885854550288938750022560994399929,354244615769565360657607717522465986235,656331756252730277163827831643014455228680643158203608022175635721765152653368223499319077863104283317718508613244605,76562253588659194620176958774005084380834768150656526198598222301875584386853283514589894095902185150,281811264703101614960239757234191734463,3723877189608053087101741962945,134472423808343525672186717381100637300792832267970,124841793300747492601905202170776004344207089440557184025482186612424879724017487249446596,29856974738307892383735682780534470,1229688495957310027198185567452976689892487199892893179080881310841992039488809030431190177096856095626952,30830530399283615249872344632399561,3723869935610413561348873787083,10544838494668279926678850064167302132531156920257446418125,29856964829951874786206165037913806,627197981398296122328489646276649651247798425109527648446220619420411578030216380731451941015547753371344,16415090826825700055800632573809323406120720081,25962752021862809743218582783792850,281816538377193826839723596556755277525,3644650234838872628229469378263,30506011848043778176200975827375832,180788070724805870143923079194880644827,25962742186043669632272908510729948,252563705030939839788697532302248220381,212686865117708156381637121325188814558,269408099157033899893044085076450046244453651451057888,76562253588659194620176958774005084380834768150656526198598216857357713651837867805448270008257976035,37321961263987309521768161523144421,3453610357190329191041648706025503626077243061308365144666022992016764303730841318,30506011848044368562078928765490920,1502723302341950000475438147745099728807613035531867882,289786957275600183955413381805773592300,350936555684355638941192705867319154414,697754600885477211883748728502318361967122274891102690549785204464,25962742176372263093350481607530226,29856964820279139559226904380086003,29856974740725743986942745207379700,41216391921714895004714603023603445,5138005863614841834114987182298313943021964662293940695232963852875401586197830888736602582187273784861497080,76562253588659194620176958774005084380834768150656526198598222301875584386853283514625925094360323833,76562253588659194620176958774005084380834768150656531679541621732848338696142505261607483974040524542,180789044280397931634582743388680099584,372202663164052316589805480618274985730,29856964829951874786153388748281603,212690516010915964745421141548668557062,22717804256813466701143979221194503,206045106109574001941288112178397484808,4555904683533627465186666747660,303082807254493345260005092149665470221,3723877190198438993646545803022,212690516010925636152086164764332398351,37322020685109933053746711951349523,29856826167367962137818615895332629,30830520495764333570149508827223830,2308629782568744379888528384419723834824471,25962742176372263003291684005386008,212690515951494842859830994535776786201,281816538684202956582497904731738085146,34401432877147376757435356195067676,303083537579696610674488624275496638238,346274602856122751956330644648507905823,180781498580257865239828013289903986464,25962128092829455029901055595910947,455767690506018993347860262,2703702151933648721566110947111,170161630516349590460695502751419078444,127329988175509550897093446510690733342762006244752383408232154369512035328883041484969777,34401432955729326045929121403639604,2693930422095688636439908980535,48260394300339628812208940396188823670979282914535090860084383338979694394,5810281573614225404903163722354045362163789039719860742063395904722750,281816538674303064078745417750848739136,384493641742418403714071064550631121264070504119810699002871346882412276127554,25962752021862366931282220647487300,76562253588659194620176958774005084380834768150653537793437549378221047534397276525263276875578447685,204715715834672573900997489475398571847,29857420400348812579478538015905608,30506011848043777960030392468412233,40242836246231324739686423089125195,40242836255903469238423998906767180,22068687851210498055109441380161357,1481023850745009971775362352316112852752206,206045106109543777467506034965490145103,40891873363218994166102640828258128,303082807254490927555939795688977864529,40891873363218994166107038874834770,38944762012252443193167342312888147,124841793167336008108736730237635305118502483373428833723543728465723968963704196535195477,26449272401929003310474641363015511,25151990531790484444603100012156762,219332924006678526883104638174404876123,2901971893276794588750624522022908462208860,107672401642208914668847549764440535324932992090149148984907618,204715715923878001794837172006498735971,37484250253795317373500194782680932,2901971893439053865579837921443282954590054,119218648941551323950340108764434003648393920192900638862644846863732269474660747359254051626664105833,904040344814216246511890287541567807235314452946589549,38944762012252295673268945161787246,3724019843887875353464639592303,303082807343626238195071916825347626865,4912455596463658604682418624370,3169272790188170816862733473652,40242687687381390667784777257949045,212690516020814649356425727430185981814,10544838505994917615988695301111162089145938901406823225207,24990355211806855621437234998810488,40242836246231324739686416377223033,40242836246231324739686415571916666,68633236063297772395377079421976139427980741255135216863326425878496822634470301548306215926537688957,329669314529129429085700331937922979710,3644646608061341673967591004031,281815889647099267244372945263656179584,40242806535669791468595893700564868,30506011840787713996911622384949125,4912451970867007538901256017800,30994037522090575153807239197202314,281815158995077412426246040418568640395,29856905399157844589160423312856972,3169280052597579674625787303824,4912451970867007552095396337554,212690516010925636151978058582066206611,3723874771756197643273661880214,29208918073457376189238369511020440,212690516010915964745421159140854601628,4753995645838190659735691204523,29856974723799896546075090159703983,281815159173344404860799685675424421857,281815159173344406041463374981989930984,1034939118681956911000270667075596516440129230314592705955946090208680013928054701284634236918,25962762000337853134059480454010871,170161711646008561381985786285230659583]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18947792365970793114111089255055331841519879909642697867906234623282543798418287974032159889122335187131643537311040856349541584744203763116101407034599814373409733306012239829970328745661617464826508081399310085286509961079131856996532979516704621761538392169942924436655928753020304758444705931970083721140706434228392391335039965487017378991562003329951553180009874087865800446860794942276450022009892021143384455354159014809669093070668995746554683845763853353969743395737086249950437001451188048004490258728927051068108264739276973675910570811805432080798772850976951977656028560015939008277162982795445024822433073178911987575160356141153292382367801238552005490914582979329351808705935399414995186173157232054289277450704806286689874859268031316370912898545215811897053821522795075652678507625186591358571202047622758509987083425160628681899611835455976884927330182666617186817179352785017502873612137480317060247259901252601417794134314908493431693758911494183904597612759875625202498125339721572793928722725421260817650972129825914534007555868485202744734182215086761018018967951510864441012043950769513682794250143618535815440591290735260395597838382588174623179801154971660795956470005830570338693465257732998921031370365617160073336099237642171406633713428193621300828935820320806494983672114645249320427342759264622352521996836313422666380783378164480069492536386237913838577168825763293751128493992276303343213648643543913615603654084853601488371673891086290392217375357956494636017299279793503194932207993856040498580115609052950231914453560163809874308136523640998781315848003412335932767536665567808017936239258752446434418283770997482782116319359821323937390010234486757443592677246983782662070822893977602106901197251372141144448501822562319356901553601503012700261521734547743406064228263282427730505298984956907694873288350034435633188047743429341808853730871430663959378792409718331197804850646758514748524821081923750711199529155142590496004657509848112496872635988264168071975798658095312481852974374366046764812038157099239972546206890658980159706133477636449857017475869517733333705802647600706742021624800778979982829172969716888785799334238759060678592404694994950317476298473526941469823492932168475803583599191876350797783207796469019996150968748800290062437558085694818798974976214484337082741880437664180691196133453842126487068736424885245225954648827856348096382165804345661711000925620507148701538774078410060171174978700847023475310362871037121067923031206293611815431161213064480552383319457588777872538312181905646656713137436975605161312748965029779610826162482669231760266454210368577144017875584669288892169019596591786209113949852761312467378126252257440415752165078614462166429158712722851689916607973878820866747564358617301435299922297076349444954167035010630635771616748784535019644708705568412400798141050896113579136320145271024602289859805320571628362248258536982091581713258050794438944398525660739895830579067040964681778459443733219993091219202622540913334464266055684988024049442114521847331993501218989096404468407223974792954887243128597253412607823379702486455064077375441358010332347928665318505445071597755598759619749999113325620552808061227869796484867810943401330043507416539876180763168709019399018972513445456560073957625013962571982033077986766230158834407067036082994503564415538255554511361688400765856544699561297364496696451927633498918445959648581429415091931392651782946023671107849647445170040785899782690187733103413995550282205552830599168299081816224502530888876155506710526126371362915363529273417470758202576270433909646292417535146643707776)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40891873363221060687869446086891522,126335341539640238421091638941881559088211859076833600112023758895508974519040182885390341,30506011848043777960030401059362822,25962128094038233131441306458691593,42269383506330724808859309045880844,29856974723800339772459163562973197,1005799587227802531683960924766967008064160680210864144,136649414673,37321971167507623768772767603922963,200727545178482882498184913062997465108,29856974740725743986883362989512725,303084186616802718602122595749840820246,36997412985259796930533383787943959,32845106246874947568039259910317846983798450530696620667651118909133868172859211814936,343610791803286033674377261040223229978,303084186616814807565170953410467600412,36997412994931793837440328041502750,22068687892318255800852101250422815,4753995645838190642141626112032,206045106109543777319896053580405970977,2482854357028740152473468802026570443397154,4536115777825355249546074101795,54455112777958980425764,27422946905149826026989546490664998,3453610357190329191041648755065360933785686528775470013475916867816416213606111272,23853123972658047144816119916894249,26286993318060046896774012997834794,23853123972656866553195402505590827,203386325559850936588295129537867520044,3288105366537777359709937375279,3644649025912980896623501023280,3644649027684030461684249827378,25963197755239945819331059543709748,3644646608061449760358647896117,3644646608061449813135206029366,3169280050826692261144004302904,3644650234838854558846250686521,212690516010925636151779867209354745914,76562253588659194620176958774005084380834768150656526198598222301875584386853283514625925094360324155,76562253588659194620176958774005084380834768150656526198598222301875584386853283219441988916549359676,76562253588659194620176958774005084380834768150608633154916824639377930807995913584893672318205794365,76562253588659194620176958774005084380834768150656526198598205968321972181807037272608737371028035646,29856974723800044120025480812861505,3723877189607836879129082042434,30994037522091017821621812698257475,5199430377267353556949168986180,5110298694438806177156432042053,5308429557937433653837638604870,5278687557543279717963870378056,5159845313771883211573554452553,5397655544949697129464526444618,5556111869978225804651614345291,5120233650661538181613068163148,5437269626206829298261298419789,5159816296010221388152397011022,5318272621038750063339484911695,5278658539781617894542712936528,4991680133381109799695511459922,22068856281178113485268962605668436,29856974740725743968868964479965269,29856964829951874786153388479780950,34401432943640363051731204000979032,4912447133983047440458673821785,3723877190198438934259764467802,3723877190198438927662693783643,29856905399157844589160423312758876,281816538684205374286563181407927277661,4575714142308980675212971579486,1022705463600288498775631868003442253255501967199920189084160627744387710222960401932102441055,2003795266946496588842850655980383863052384,204715715923878000761675388690687989857,16414829489969284127477428128339126327112669283,18057492944369093040353259942377423204253520223298858257421581255968439614777660625085948603439204,1287211731689061386545984753071077159515751818330380389,993848156205877428237179536917616913653569662451259494,69453588592433269232978687593359658267971001366815932320658151382362608962072278169678995673269704807,18323786499961828440004019125749705029382012281222935524876449908635028606410269004169980823509096,32886730854124797821054468377034102546341315057769,1287211731688832716795413882423629771671471279035390060,122047519106602082881585457265569086092315010898029,904032306555553959089378686600246694100966922827077743,107672401642208914133645998553317784974322143137744179550034032,5891161413615677324287164767615104254184700472987482459506706735470706,5729401733612773485519162677092986470142877606452239024620085073975411,55635704398676391729268,330041766593454182076881013,27422946905149825990960749471701110,26773830569670458164952863059581048,8762981469831269181649889574099065,42269591506855611425834572349282426,3644641772358171295239509678203,15239491554430761606191198151824857336666047468369205066874637976775674474591716677756,3169280052007283877461758482557,5546251880586926886283386460286,91714892801540740355956259979051239862490114398335,1796775313462710492229787414868481536006273,1436882662589568637706964861968268543740960822934280322,656327848222774820299214395970361204477976464141807407172535604907203996896993221564577950591003446252373942158334083,80118145535006691931056444820600732968502986345435474508366162708398925402464992866769769359253350372604240828548,1229688496758345913848752253855235201305056586267600505202805854731495328798808006439414977211742565210245,1377625204637556255077678711909947422677128,8440643870640845192185504309606133366872681859562288396158189685540795653405825420039099228021236313257777289,37159692092102476203906832300873866,2482865657495024521249879846918316976511116,43242939167307185580800907216590990,269067110374411333703827592395443219061448975735952524029971618702834031886248802634995855,2373971973440353332822661843203198518171793,3644649025912530536666133600403,2700651024622558960846742299249443842988181,388070205934956382462777496,1959753451694965156727820156643886279969294502849447650138046978813163716245456925805320378525,30506011840789337598651277476894879,147926982200271610186625789351185126495314283659989158336802902658834770824841974043320429602969000099,5279133646005376947520297605286,627197981398296122328489646276649651247798425109527651439375972657760554353451521027288110581689270507689,1547629763457461005898489811712678171299861849355524275,337661314198559789241491974128918993077,281815159450642974103518793608595773622,38782482959815115313539482408294583,43242770778445114142980012639426744,40242836246231324613532849448196284,244591987919674398055284643804702349543,27988434030788059459882718994626120348674789987833969198301658912408038539849726728436,194752810016266524443935567457752660329108041111809,37403150329567397135260700890536196,4753995644657599039016400853253,1034939118742665313882876840249572946131358976616150081712521538965572782656808462135200946438,41948588736767976602444545603508488,4753990808954320580500775770377,99063208202,101210691851,303084186547469613035870263197219166549,3179184781248341409571515668859,1878273505521935811774504507519922301444208402791950559503658951969773291847216521074421373322,269067110374418570709404924657657192248012018730193353404013221238086497985249297205598603,69296538368022790864740688630303393052890091557759724509011534483231267172350420692061241676757197963281993669026,311059879219010641680865647646359558563,1269252068551100783196012873192609561510283487569254822,1878272012398789161551678900633510913423823699885299385995031954550507683897327576720712702383,9321351819491303499392189658481025578274776701319986613966340539355932025351492101307835187526351506485909936,212686297131011091620600913208608856497,194765655403389900138922214945379438355901134772663,92608828747828997481552431267248253038824841768335608006613437,8478221253777267435850191087759288915079767386458331036194377544257266989720465871605826427394494,567673334280936518371561375897255319891929778489067745624047486683451064852269580376071343441218929100918889920960963,32845106246875499990833024575958429351986939646846151985734095432522908097514566097348,126048801236885780642108040420859921405774057141492050411496512956819208136722028266573089733246818763,68036132011985864137164,1034939117892732805100198350650065446677191293526584979957751720518851184450517598771714562511,1878272012398766927656766490350533768598729884619451995851434379462951248010448968192612669909,388085111192424704211261910,40242806545342526425350395924060631,41948588727095536883750793464879579,8478221253777267435846569934457381156061780841345326919593304798586109979665101476392621681252828,269067110374411332930481469588465426444028190432372937981804587924662586377617557896600029,5138005863614841834114987182298313943021964662293940327374165091544377669415144210099647378990177840995080670,1878273505521935811774504507519920895373419676175459460286828153452496084919596961130690484708,8807608129509527480780424545293307668142518481322028409500437783812520422069860958765167245440903021718510053,8478221253777267406212844438901108277902157509980884057167512457255458715963413470231986490677734,1034939117892732837672465984701672418822417304634310524595946777733527845523321622713025534439,1034940113996222162278026620974984873902576308979761002498620633207374661237801280979549133288,1034939117892732848528636918349357633905790885761580480283443146598659081331765725780366170601,1034939117892732837668711192044560428023542300699140032808634461686141937847640580069009758698,1034939118742739422631006964012487969384644475138667653225878543224067467585219882863105776107,1034940113996296271024831609439316108908674334376721385125107024543212631947621497056484497900,1034939117892732837671803417052380524698823568071531930152511471272199488414026020387540802029,8478221253777267406207413592493101261145002338791229419589546549714670756973497510541297031682542,1030352034990300880231682944526431317153801187781832778592899364461181218750982764911481498532755722574319,8478221253777267480319781771639356446285629113453332676125117121700906810668637000497164621814256,8478221253777267495137550028659514037501605007547300605628817036575636411735865408407472445692401,37159692092101738279995128829876722,8478221257755974832868001284078765940480630547524803648587013731550673455241233917153898733345267,1034939117892732805100198350643481821509862210367689561265429977336317718784989496525484825076,1034939117892732805100419246984601277345597340009785259579577619996556421690576580245731777013,8440643870640845192185504309606159603005643101492471576307199654068969474829712160949339468498899631905806838,1034939118499890989715368453674541013945623499756161579786323901075393865797103834331860802039,36672854840491326939714692990802424,8478221253777267346918245400198543070759264354673013688281956575374156797361676958315338117782009,8478221254772035414403853014395823963045102023263221719527861961070226364085818065226002067462650,1137859782681682866875047485728736684934637377071304634950063816133381026812302894787712509520299037923835,8440643871188158495342800829041025413993635306114814910838828842221247906945689713920645702539821404790036988,8807608129509527480780424545248829932735206311980322772009123396905895719149145055120980359516698101403458045,1030352034990337547874207017162529093813004143715374550365038335794247433575879958474067713017610602912254,7339764534965310485278285446149958598273163527387677909028165987212699774487140311423411660220011749381872127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7464008618094407713131448684461997754227957259580715223688391316759896018216200277697759762916533104899964810815051336638869305129296385352043442224532007435096603237744144719095865709723516079925437694820351435231310520324018285221170119284200782995281177178705597184473194413493027849908839071077765492487424091485074624782461089912282588305768723416486339696575173066731077493337798654588312849933102657148877658994789063129154375867466767240428377822799536928140251768727245702416734556351797507022488474985697186386660207026413930862949126286542170242684763062594594675683073254776786728880136222713129862114499464769065085637859120402579296978982569558639422793306364023702947564938306159194058957426788494780764968635615028016650197490974451749306754595271002082463254792267096850773629137993374106156101832398799239650301818822065928877173618344711650561423028199342463266889837472235111794345548465635327533352882324661881349274387763022774362366632339461477697514536924912691529910076726831256183091927744695713990076694936069179808029145130791961225789014016307959938198227683469499291447452059066188439528907891846357782092335120551339597117702035955647426217606888307719023057067873399866185792990522591790702761124701481333418683865770375094063195512327713796806756108398870833044334279215603331445263897962212803128484852170134563775873718259489467971294405867236490417291712699308037202063525554063842331472130859917474198824551375806092678839023917946837724270385231836577888984903827747720288898320602516743746133228330087409515428263502834186189987051761348098093499167640738173270079442179142425367251457097935469796265553318246313616978501212977535948506378772456311091493005766525492005719813511964430645052522810207828979809964158261244231486378381737535805117290286260118009490719617484747628922443874917110956792755187771284830034567434042766215466364996836129146291567262538168901062759592979029052872168057771225522919952668760191225108939706040650494717838281936840459783710572879634525429816587840320745871596780073800408584387202087504090895439207458605827820527199009021012236074607895896088568861946573944819014720044220844812302006276263990801131026972522939680301423129514698220108079895653598425915161890481054071623008286160652621079151450655298804345259566293903240493985993800239008776823333869607669487160998374571324134369684594441012458156836380283482000829468149037453829719747136500291355618101708041996344586900002079564674137561294760685802152346785350061500677369808840931189138237606389079842224592533828424920381753958051030190880551677954004230935555445682822162219326293609525614784120755285703091625533681601972615835233850821463453404606939840174014505707848520150641764463696419915503020938372778603075781578571890116984617799997035458188526373215646113038172902656493596789370039924452755145435951325603865212533387258876808710479792228838382348240946995012022657443433741896836664591487060580899726527796692096917625261472127987657575748576594487820866975946684003096250283439019752268707950624904180072682226450853171264314636580287720618986797701797393182855184857828225476335000208587969189908079440066263697152396914873097490932696543449068361365944260558967878300564199219194593906009225666734368179717266774244199917024905821947269184773651825359650540676181909018806234264115335997569109625247955870739019245052486666599748773417945270444730189483693784480353478785751788604443926208538927734585619059206538775823660605712122380968353499848266108865878469095727869984693897189491417931468526806947124994398625736233828591364903160831340626997630366811807680052)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [591099242406805964763277190293842774698437707082763362748988266498651341704099898459933309482243892762263911191910912,1030352034990300880231682944521002789975211150578208695977960543753708513695575980388837746079671729101313,1030352035057148253826025491819961575501454929645876888402362635156337875747031582920082501421259192113666,1030352035057148253826025454761969891074439729215092166358461328495698116252822879184487435899503078644227,8807608129509527480780424545241424669870358677685383764787925614947140092458550721894974114148380057763158532,1075146929900704348978407044180725230875472655079940669745786610180366058326998800527118136659827287497221,8440643871188158495342800829041025413993500501442555078609848895267592317981758269346542098286002107440011782,1137860329527747009202844609655634036592396100960615502489482587446153133865500249158533871364593560951303,68544527687103256957353854478038901189226519604606302431941947600639337095159316666507373844050445928393368246792,8367251914929029404624212680571386716550002116686528430143431631232955634434095357523834724512166686136310281,1110983392621605205558289099412015236381466854009641094129430086762576489511509044989298637661572863990282,9101171472046152706334875215651711220601004722200473264518361994816108895290241261232182380325173329609726475,68544527687101069706629071466296690949114120024822184358990962065831150012109137798606024507967127224155818269196,609280023460873688644030108032103201356167223376121496255583230993969104590327306894657685255341249501709,1022705463600288498774858548875139748028708053860869295164411280069993957278962764322756401678,1254326509208101673636908547895201692728371707820445088564708478558275409813605984809054302318851780614671,8440643870640811817388068045386126703919970034904564642290639733240839570663365940350656937302180832229825040,8440643870640845192185504309598743481540271865788702553376721345720679573780579962949374833548142820680899089,576292523173098271325449002891852942738440189641726200826808249939322508739829720966617557614321480787022476933700114,8477339848496753085966150093780459290380795969651300790150483586017804323473555933767645051369806696407996947,8440643870641012066172685630743399278006681613755195217430130386627601605184286278667712326533141561004366356,8440643870640845192185504309606158698379945934958288758870152657203590154327158443355225982616964626353592854,8367251914929596796551984189124795681442047370186693191174111318786352890451156797307622073560348990227192343,60127351070435823495399714872183697246840397771751979609357872461831304960506938143679081677193618263570605251096,561516770812749883455299841266475063170438014034725012289626339622363563349396326934087991204541137023740770483542553,592299588153653949830488991550492844367221242501753515266070940554835285964785413651856055066728620313429916598245914,1075146929833946601983387374894098099897860922132355006589481832356980785059449004304697238525259840330267,69296538368022790864740688630060351938317913332953595549030815016780079745646147833386756212309524322864997702172,8367251914929029404624212741190853129346277238217515301475782990756455022313553246623122035220026798372919837,38097062498528980783130084123233276522693836790153166312039794152661916894211066118589748680442268992243470173303391429696030,567673334280936518371561375897255076850802542765614748454677868243308085989312619788707330761895750371715855671204383,567703696294495063393679081145515685989878222911140898228683062955156381842651149001746766316995352560871744150280738,1878273505521935811778480156060131791151536851288498358850711246149593967168036987342703139372,265863855385770274006606708392927173242,69296061313584868416949875326804906369184046867813247565773013670373363476914063183604020931013767776854580763262,69299767614074104885429036666791859751329861748231124384422594901910035884933919630170288043010441487219333110487,68544527687098608882681550776564043802457970683514797159533241937418413759376068379299949529966526532723167828925,1032591779732478684439508249260505171175206096454502936124646922316752546210625148745940629029440750459874,40242766921589124758391021220961251,126048801236885780642108022328345978075118522208525644265958682897650790967238583290923391365282896875,4650379954429431958499830791411432130825490171505776929695971919294026536868635586356066849887156322130196707422687566841,39668008507369345369062219041933669309561696489656806922442905953196847054860311684911273522835271766018306450908435382901759]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1279976892956035947077195131747825049489506875671134208926703225116481689740293368729313058085885234586013795660178838403653241382234440962495322381645219755423405447581056091486420571823069104069563729009517836890705011099719488079379623012316764552088111017407489453060825225913255336784021373571742655778064371179362573081552898973795281485234323775368216364479894102399471158553068842784546551041275579950904050725205481312464938307318872781008276735885568332672576058397559230753090453812813226720982318011769469312104215582093104901141177100231245874921512626169300553471185457502331438075583405068991894874943893659049780076535122580939430902253202088990479119269291449433375362614128970291666908655810649945248162086036257612555013100459018532644910231922415956755822606419077845968661802451196242696474190729401378136487805517274519878066991919118531587970579883981545785439478202679871987582401160864833938446558616377254496961683651521720576534570480763847143381863867375549950294463844182188826877386332557049609105154948528074006704243260323903995700259714884341464106606191080419431565371001815830590837846289169676425792465287472121191535845352177133658311717192456983987788361588736487779620578044858858543906227083768635790755567533903999980890295646103935101452916269132791984736617800472778632291419405204304178516073770200762504612989301081637854998454954394226943615033239184070191496061013126487816337967093296665961565339748205708348655860570315631943014549184153281659658980144917499560107852487466217590186684847766123676576829010577786308295772899920915592797803338395078367059136818192556147056591611170685962529394210689041464407971549821961793855867834937781268938622242651872999803045113606919500022828641493200914197433240448088710249181152128257413763954298395979256072310102821230670890615564368368932620114697889886668399891841025133536732151988744227566882637419041761567372074936805492588367066200745691014041921675525932549585482680384498363999565626806839505858480295743739069462550253107139196283096203628257421168414536174254649543156799321953341153858815022031305945772211052957394771816076784405359145033435137684351470491305435057060038287202361874599132049796669440574463859829823907221447744643355025153728427000698705422911457461468990513703704571121672204671847946557222451894094883854678716795409556534741638735219315968628884312933180529513384883600467201920099822710866049713621026242204203828845470178611886381438581712218096276699076016469806823721475601956028140503882476601949187548542862485269481619843941975476433346042578233284930715307770179648363356111430274000199729582567773001767889925658396327096277780785995746477640166895678064929531444935118857873101718963743333545186275690065871661147667091862344406018266207595599002464002300121015452617640808037842364965021758417719337125349176006193077006213167528431014202196756606234947048843352574283878304163173785622)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3416556888523933024726521872500157317459414787964274909932041158496253018068524058,30506011840787713942824443169250580,8367251914929029404624212559117522053039585994666051577999738816871919125320945702906105294620420327927291158,69299767614074104585055859739928123263147421759921977324829051314668323937108901495492546081234422578514860547351,229281433779533180148254944765615196541967137399929322455426209302745138826926280396610958,417060498339991862920915980576833899064187841542456196402413396528482662587804,1193853401169280587599522543260466053612574735909893983769073215201599897762032240208650116379405870800285,24989711416489013764852949767593375,281815159004974887521045105129060310433,30506001937268728167679700815879586,10073614885225475727112913276266032047670375136702999201471819947990307407828081068413920800060541916105776547,1481004571746467187767210688394810408148388,23775104400082959653978357314844146544851131814,92608853171966082717407063948893668435824549523437385225969067,126052639350814161531892061973869236384027011551203268073883574310685651534890370675732985383047241144,36997413005813602061590875504647609,4650411969010423400884622588969361004148127216784955821408694783303758905639926363047442264214221758227015200189498629585,2510172651528367620897641318420469203607023,44708560410996401661246302637456191207924258553190241157922466400968132188028669405127887016343673276016322770421129079266815]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2336173606520341084990574502453922917259212872356046813792221252213594088585281319817359690614648426989619828204479633385361726957636585315877927903361966103992632672255068612080341521816555111788875250294864134655513966350603364516503302599658507603652316527591408199697620696486617302909215681205373781488883261184810005237521323638600971090523166760997607885534044574126116964201963191263381205463900015703872631022116433450142247290350209922663217155408720104577530309246101894912928793753428595492860492550802375761268254138442935195346732036816221926972982648500134235965614602295874325857282483402748384857979037522473802975781538217243918348524142919475474592232602554093881555610450040418532295942282404224818855154030722004389897986720411682884029496493603656579941636969372047416280166007167283544283933023455632973613810739930668210523904307421562490930231242782000884570501061009876789702933520231433599088837394023859587661304735358441433847733395007557173062490491718742856970384066056373585396794243965634833979476225876992821338832814002017505951219148391656539908631259899055765303375586707779820320477507041875996939251745755519884548238572934159737230080376957676259074438566420402192394992157631382038534112705334449202269702537462614217525522710536161134424451624029319051454127369340107823015500709909831616093313493680402299906826756757427880187554256581820484710260024254643035491072113763418983756129118671805763503387521058600118963970609018503477305835156457617362142462750215362148285944096082637375180182890887095452919228721686761524524971788461531252329679282392548190649897799442000404988918311084279652089644029114678795592040380327393985676973809652989156584147745387532129031842530173896897988944973740580311525749656391421474881368228142305562262031136818694872293720559467595173658481499273296565635095000231988024698647724541482972904448579977063915738428955688017892547235624683031787450410662659849583219572168174017452257872549725417204145507548568885724083539979728722205156807610517357828525932877637330961439150455826207452040164595582362867149733412939916592170963338665874066013308984640586397865308152896422660145543567343336990289609986384851010744715594546561163391360202527125630651568235716930027961494173214300820379817451851113716766268334991643395207398759623715763337848603541070694678532967348063360186544224927923527022175118523075983777647231665973949122424582587980458584008544046490608582530583441555548786196349624967501088295518682932021713722328447915564257425341739874018616088253443266028839215885801131177951224542052478761412511716772644349528413475167508783945374786611936726066814794148333962709238668558484764259253607073508125470421526501815307695153047495073703603017622355826375903615141266832792285600151690518362456268922619860736877525851792299026920)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30506011848043778176238361639624286,609280023460930726649171183608417901966008976306333935255624951717691047797350080190640410963001013804641,1878330697876426004348576884491382772168706584132055014303737132783564990085441776987083480727,107069799875594255117247568271252386866079163740561418129350297,36997412991305459100454209546624667,212690516010925636151815924593944469148,273045696265695054595226689630611115032380240172935797205094365305826944851556153539731101,265862475865002155865607708504244788894,1878272012398766927658422815110659159765868451568614662366096663650927847839141211523978403488,30506011840789780320482649636118204,68035213471184518258388,36562082837719438839531312526001995486586093212028161094688570,2510076945733308719002009613463812477591356,8458991859568465382927456688680094139230280578246685870414270789312633827201889164704620636901922191645450065,23772953751053621851310127175548314424260534098,312083864372292717840813256473056250349964392554867611370640444538687321119880675112848921233009726627977962608337180604632244074,66696020751470984332238641286424865389959195665997090630246276,312081715910110013832856593489601177812898956323221476143434322279256458623556418909509871549329292851807603489771043911448502190,8458991859568465382927954254809406431863636901140381957444754682772942701041119916517364092999757294353883072,69296061313584868416949875327351370926161717447531420913343764483143989242556547113132364628366379190723671072718,567673334280887242071887034859276205291784565454496564482404480649801431971342543902010735123099451863352606728495103]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6942119025877447015108576387661537881224807808515244667741501416371520786670038072948998451410751488475594561459600789560844308136289938569188211824962502424535646841968348493173879104637893152019678848223352305386823143387304771224401640846127510426775646372606768823565133438799604586269165752936519568169005295950320307721967310188277634920490509034185775100120315789786284782653435302591558023062441212235031949367158328725918916787918383465915533013866267015203716258214549684387187092303044695073021305215480729897877039791513683428798513679545783446513815540209940432817830270924854668320358741801746169502179427995821686370217626878036672739892735309865597595511567863291839190861747848478999993236101848630591563568608215099356108515732571600131299155784824003879905278707647705755236289770853974428817087715729432037143160358569780944170102585303066329833003532009479378449728752394771988664760800473479164401260186989977763505771368414618472919042976096746960950984217248884624863335341246315013453526016150199980465202767761225296368459937867282784033446343081718573682607389259085293976056695223680503159970811440712075563796802737836393236873915158725698386443422506067001034057818991170275218058464211228308709657107965895893212082894146559504502734261528776561960684009959247848198081201197443815139661753843644812839178927758999125665150849444408799005224754039473333043564602202848135385569187106608371652713214393813370067538723500612318960771217671267517109187923157345037264365239183658473246640035579173941321763852260378802658340735683932596411321545257802659852312745965688125886091245457860085273528522822022984946804383497931187495746597748274629498625549434553187539970480906972462645528567285296245433046049946228671502225911481364878862194356755578724514511491788095283152487649158758639417774961419924269769511729669939413463073947941321339698144105243367120730833135314644555244581880466009230478691270324362115810394784565919200770283763143283854750010051934157861969602244551974803264469406288235594747558988277500627504312633252586218147754076049947004099705756670456265577805554469553720836462772783111839153033865271764801730553670172561422144555774705355080778167587102916161925287558559971822572677428509360901042623402834973915099908371260027011815051621064538497463797486691105069579610627675404764741517675965827598856855576089666354170681156607801251321217560656690514895551936559525164270803276047030135161393621621569953287994986802830843791261916213492843307822608139477661382273391886975345553141851473391554652073577533896647882709970641908148825242765198280378841838147290142260712924369585769387451100895659577608623888568510620449913560689490277165196369094776899711972695215717625611491801924761653623662943603106105183700959221353312732012434779182399818387302202718305924105531589004677)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30830530399284353119635293014466611,32845106246875499990833025580466355497187279857770655575399459719919587553720043872308,40242687687381390649757184340434998,9101175952356189843933504302383251432079405631369210748985450019963809366449214917022884192634508010122747962,4912451969686127687807693791295,1032625135306051995733121859591146689848834560974184855603726719904652496851406046504897710392092448563273,3044700021254004619758104996994138252679977007639236578192427897708164547566714694345877109490956913618530630162157726072199297736862,229281251513519542234858240365600722624660473170928986209819199544854472131421521719107765,1032591779732478684439386699059538065587816260109342544157779773085227836454763506033064305536243878437062,567673334280887242072754885531420248448936054077094550827724793499736095272424309862553027931161529686563329534959821,5268826357454697207372918989059,15386816557235698170056741588211305870366697728102781513658278954496494193139855549814496280289564,68544527687098608882681550278937213478073572779068791222448143349481497536554060620203412462341338203820642115869,366252112566903269287701461187481790442230590454702332407883603128119592117681990327659443384658875911619712497160305184451174688,5890273409659585289923336435957398459603238014944446729177297107331285164620660186107821552196542739821732130,29856974723800044570458016686973228,30506011848043777960028193713594676,126048701006529800992548046792836845132322766713884458838694521471341650448018477845418436733157089717,126048801236874839409104834327632595022306201761804549202882862024609889989733125092955247312780763625,126048801236877823470325458503078171227572748538277482700649912997114196581497099022910151942033482223,69296061313588696172671544068380822557491261893038155671010878594712784066088821326876892757013339736448142778879]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 652171385172043698514650256978390650985934519525993728305031936763830226631061708509970882365706084878047070418468398909554424509643154782496844459608707625827174376813748496258980138626894044204655792671303613459530903315603321638739768729196311928781875732650699267109030228807584037627482882737767291730460578045699476575546408965494283072537561646934236133561083202239964439648786259553937575905108463333862156101704447905587203168197228560497287030130733297519756823794040534742733662544198825464166709057736802864446990404774301541497972282732962661642884456222531202044645864524967881145090409588186305088064568754858882666809667952203921770249009095085134879996378781622450040684387549464058484819247625328640381989207986577218714485090216625765145326464104835742027973446563694479029866457890938753342447371016118428626509821549431156163054235176908320512442298561801797131387687100473682196064765589813585503111150969053763502349343477291868743080553942351066585765899816593041288284351409719800546746196208339876482502950991924631149326739169167609647750610799396884134246345708814020591220287424144633350612356008258769374246305685621917776498080561537827253688017892835049514915903047444505219161094430404368885810024877414977812354813850802277051082309739625147199509884088710171114666569010750370004227023639536075300884223007589073829629262135834461539347952397502666781614225907136284376109965762669659941695015939109688232887974004490652852241297015551778580234563938709392521150174571764965278864299930678567020512368134108043442684350074883482493954024387855687034798918817446930892039411516035410809328782221464513930569922031167749364258235580409426149142624574706068184750021328075454587053412507396328862878781760417287754080871231551495512394504957052385239462415534615232739879972045246663195427433071235261994912526567139515823882954317675096123279404908447397109679620964127092403545406128294542168909006033027734796173848237177436436715298294325386361120217947551645091835906073389412902169051845056039361854399426035901677706472030913283300448707120543678092195588545681802569298687892384474469707529776241827964929724283411740837744195548692896712638688026374560598516497454467091211266716552063486085525791832691871175569959162644805589659945047343977123616009648182053660186726269971913857712098639067964888989829389190908047833334423930644956643246973994260275050983196851195634301353899164346021113965633089024722789960252824817735074972781776280136052229740373737899151113547717917797140739120395194772598828799198965054959228676957428042720273885425040388146330018655642741528846373632443665882690681024279284041658364238075416162655182790424832074130391796801751263266642803960318636906887063801363517972777525383370371755386825350263334439006055964104444005324027165831102557996643513535069508)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1021393056021610034744166572151565169135010285897678518348793914129406130796983178381044599459478289621630,40242806535669791468611287131792025,102284436122,2069001871613459173593639282693170227159707,229281433779533180148254944765615196541967137935147207220161164699602377370486956540142242,627197981398296122328489646276649651247798420690178262618916592495474390235855819106861325980796239061667,40891873363218994112033057020748452,25962722369331634455210688206873253,666178349771873440103419086538918113545650595577675194164455791686598344127832134188599837672610904842921213052428987,43243523518530599723453031593026245,60127351070435823495375270440467683413805176423491067071425254841107313725499304458286829101596458223096404484807,25962742190879372856670636689335012,212690516010915964745403122748622676715,38097183610445978311224041761091606131879199972631525409233881740859348186834340830656095890610875276023118260997860521780022,40891873363220765341770689898259312,4991683760158784831759117427570,25962742118342052648240021454496668,229281433779533180148254944765615196541967136953810972645269781179137907493299792740721645,138898899253135115585206961428045551349138582283657088541836972399999101443981852357171039543620641775,3169280052597579674625787306993,15386816557236548102565519628632989003744694529568169931844014004861739167801498351524522640909302,5538283262562360181479954097227737448446325229800331652420655887154462893585045344315658409492254736192008716840591270911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5051161560935056315789060797390929814259011667849362465422433408030432127288129174253148837944316930692054389359866738856931591825747569428617915562101703180181958783438980016741054108864958186025845143811357659116504201781316848318736721883350699020949024281196555744719219147047602411812809454759986251052406910291128465132823029243582742975616390844439850267686048649657595669906853312159409182968797992573463679706699797276136146578533271933314535671419653307161896679110219276693866238253327518088714558301374801185649511048757443672191389259347058277619975673489639451556728744833947413022792994686614870202831070711181189449451151574763267628263249456990326252942964248284918708099533347621591812830779178228037542748142653472077562369157890647855761345123425750380153707949668195576112787951735149841634307418751737342710013627321307552459871854472527818288534423816429924291648141550982968519982765206254742053209921776855246303686384181629140372579725055297859326739285820543768781758617909497968783113088878877398232037283920369772778531191225643403120811762464258129646513151614989635541812345461841491574994898224738458132946355314046593275281566671766679680552152322646231848976115317647984589190299121614718760695222844554403020968419545428480765659300168475306855580515183227084493940728329011117548775900084055150043608814008020886167106778801591312001497387359015359973374463281989381267639254619008416952668842271929845659506826413258797883858170523883817262122298556332466618674137260808916263068376928426515135349305913919912244158087139923943045925242857107940347867647367394230790470061086052495123376007087465302485614684982787068116631902561286445813125121724941434356748056258988689788375329992972383115694464485446376105231948923970719268071715280087603741806059490028298494771431947876143060980165822115542956996057949825099121254424531842890689559741604947164785765213164254194232385073956796038622128204562976415399630434768228998436390258250157215443443122157238127810965898977628822906889705535848404181317997429107186071004050822583604022008503240859217403492197314287247514050058711197061618991657297483943918476675330671746022508797341878869480251096189703216978467414703400942179647431712976582528589031455929289187560421717031683553112870365137922844705521577701102834673844768855905772015241259787159803957797396453546335739137033166860083770788056161520005103294292319249456363747771566792920168647027690963336099070661604382223471218551512016868235357991586419436983021449057116698479513435272346679996284937988801964151473243787682181856977297113483523687174214760289019423815049217713527087368286973314580730241759648911765664153274590154333123658286393517115837091515080183366424479673946049600212801235798887939209610485900553390490595011212057010003575685055978544966935974136061025175918573340219825)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [43243008471396465965006680765277194,3179183572912727533298298299404,40891873363220617767818100490347533,26043871829302539908612491508065320,69453588510943375259495464946949217844259053893992538904378017836958008108730036277851627816449319978,568963797382029457683414894479660874283941353197040952872725125093290824088067251671193053637105384793131,568964344695332614979934329345471862276145975540375484501913277371722940065620222977427094558878269023276,69453588547611017783568101044725877047214987435764311043349350903172833005923598864066112671329657901,568963797382029457683414894453424741322699423013860803862756596919469400201326341430952575973786736763950,72155595394727085623287326852457973636658899444265379198370767409076359193885987526949193688090654104372214080559,69453588510943375259495459518422039254221850269909923965557310364252952701945513634099174732455846960,69453655358316969602042758477207565498000917938102348367648712993615004157548044878854516319918859313,69453655358316969602005700485523138482800487153380304466342052353855509948844309283788994563805389874,568964344695332614979934329345471862141341303280543255521966323716133976134175648873822840739580918998067,568963797348654660247150674446761788610874765290106936312804296963386657741846652988661856918305708811316,568963797382029457683414887063539408912705649428018022394416776803389774955869251706558102880294159885365,568963797548903444864736031719335875322453615920682075803457683725421178662184970044051087879034483352630,568963797382029457683414894478756248586774819014223515825728259713970321534349657557707171702099832579127,38944762012252443301271327436416056,69453588547611017783619982233084074868493983596330913514903133836743783735506306494164060337053213755,4660951425692861424943490788600853364771018969296163527065382418070778837802621265924533327878113894334571583,4660951425692861351607211701140895539254041893069668804171917509103064965078126461407876821688469802251822146,8478221253777267435850188879200457942099355407336455107546232759902395895196768219598074811622472,446097317110909466358948938,136925088326930760595301629074065335372,69453588510943375259495464944851086954834722502612373122245802099412870981190238765082220452414334030,82523053139771198418622338049494404379319435803412859470353345808538524381325955651955430619155401524744753882194,5546274849882225553863759471699,304686056654878271123760212,2047280961396517500974930693250345467683925,24989711411647997950219589423768669,684648040176466949773040233323364576195265009421414680217266213909746680346567406047580718911182094681125994484573278,29856945022911246256150563133105247,30506011840787713978833449515787360,40288013329350044787810,30506011848044368562083334866084963,591098637510306989078023314150790033722191399587979059441697863133976715111052300744822644295745599673844264683545705,13069553010992042246355860416995210182237063697913593570414,30506011845625926320794537317672047,38483182627593543565696197645326518313353116826724485744066016068156617181155535826770898899590486635528874730611,10275447243743106421209110289069392801928529839678915143426747815244913805894397487029815381361864564029891701,38944762012252443229196140943811705,2308629782568823608051042648757317378778236,2308629783948037376709519607059730924840061,1043087262101612806379576499035368346428104115167690276452840037747300846932611205259598537860,38182514079275920993324737146834275411907993785226458065349514422857653501234054317261431257658650106180640285830,8478221253777267487731379225101227096978754010680988781555241898315154788291001578575566093788296,69453588510943372405807717485253387224241637904368813472591959451553249803558013774237090603270775953,4697654129344914986046899126626772254053893775488688802609682772408474466033616039710649432513297989727528085,38483182629838483195227502802673915234249295473806283763503589091059655646299932982202030355830370210595349832856,573444107586049192632677841816877492281858317438973671891818062919110330819471463948398095754761001346202,150108459007687299491242738430060737360287851369036160808572375538755622258837213767328790288695600291,18824324472458768444223765541561510,9321351819491303499392189658481031909881661276208880696311890545400865900379254298643097801184774226169668775,8478221253777267435850188437380851960834670452333411861468525280336873098601866399272110047470761,18724284069197120675121832356508530627757527500800569757219109771350627100183798922796862513128621,4697654129345449003177234492236129193543505989915433681747491915536707544028567158424899073338105683618407600,7798468738473829257928646917478581609631811438628571906948167953591069943296290402362151455123501500103500979,76562253588659194620176958774005084380834768690127886773220290455927784864962770319234432832538518708,1536580894353880097121275615402801839739063955915776130599628347273559011090502487129802604899060030587167691791720897186914292965837571377702079,1137860329527747009203148151670043533764136426340412484625988888487904356141490961764261396956443809260738,666208711785481265252299150764519085368916154730744023177017146905602319220720424758273477031698120332596892550669515,10275442763432902401474161025847832774145818563630463294119532194029283779351452253247084148290319725784835280,38483182627598191473486359057410293442651037014416847291840934833754445270154695282388769424857320890184587388114,38483182627596004389643719827210962839119044799120152136592768749674682136150265999492379157634883767680953853146,591068576128549266411956124665386988223777815265386008409238586770804999220749438395462179990459899535489365925012700,30507170561130360645540441188246749,3733735970368301969457898136799,44708509834827059551148380819336159624089080298713472928957304029052718165813672737895484625087721810856716911379389710705889,568963797081648128634059965804218584537555693093963553563918679405954624174541723083967866437913605678316,1075147476746760331226419650594309454695533234261214212396704716873001420315231871357879317261387175142637,38944454997077333360948881503823088,19473153547808627752817765716108529,591098637473604286793068283051438497861344083119910905205307412221559462108856632105288643162218269886801474027103477,568904646974524569548605909739148099885746160820948577826955691994158052073838148380757483776485336966783349733565686,42918846525477419739903192988165369,16714488300617575247801397398775035,40891873363218994148061854039778556,4697654129344914986046897244436526073824756905269770459294537108916866704814429149755928175828039236969407742,4697654129344914986046899065688612535445760892265308106343512086530112022096393644926061683050034424151385345,10275447243743106421209110289069389183425741173547808156833466293747793391207376685762189148312364316744590594,79516918633816590624716737787822759041178700621350239134257162654568044701752163111957382699577755551508652467462,16714508107658203813890193831273738,315254232085246308890183226663097907662361598857225986367333791753944534186791382239768806745428522176255130874258703,38483182627596004389643719827210962839119044610395586140724749115646129421031517635482865578398736540478174504208,76562253588659194620176958774005084380834768150647546732538461234346140947241074671717128046358144276,8478221253777267435850188437461731800836122371717412906729584172357784531869488116715420878218518,2047280961558776777804144056641924014843159,18824324433768419273541641257100570,2308629783948037367038113050142697527190811,8478221253777267398771388374040792646232971562537001505277695599231449521382739094276513579771165,951960969014077732861443874917387911712573639933795389309652171302655000519465764710266538092091702093086,5239115798283600255754321831202,281815159173334733749390673818695247140,167499928210140301176461889275188520230,1121690325927729067881285032815872747021608,140914881516607868120082921969425360170,12583333572589503686948557326188562081027580145127797422901838143022368305591074735571096748270906,13732803380166653941354027207331941409112651109885613974844,231612009349258704849818497019050835545518903059154758429274132857024628172099,16714508108865358656111707921327429,134831242885678234715287371766528706132179909977419,147926982200280064681644755724101767993532779614270866091366457570031258712449157754769642670353065292,18057492944370125083208588345227253436133885949592954838928273440478538176267031923258675987785038,9101175952356189876530555832862694276511694647397753844392746326680578816208111766798731776289298822952232271,18256278311954552340278507449099602,37970849813664483375029323817428308,4753999269073784573876480517461,170161630466852544761167226254355080535,170160332283670170573570779131881923929,4697654129344748103899636260302324038632097105765348162920493873331384992682861316413688447124401499133814107,38483182627592176467145819249932320568986953360252091493504529016910387219493877152479764848351519492248239711580,16714428879495689549535008101279070,8807608129509460723037408111500453518077858705867662965449150281253526987628742797731125656952188820292478304,568904646974549207287682614133534364469563907449841397392193430218536734393456753825070667537745503598503416106689889,561516770812714043711669437691751251647533585521322183809195445674491580516852646767723277675941004074428690147157350,1372133491951551531699563201354615676216693,46408252841306608067134711225609735357974847694201,167499928071442651478546424434592327038,87771913553172130732586032687982893878269761483981251530119623736736021566551945498778096360151426449,1154352777122041941300697570309846831474066,9188849019100974171748564404140809740337325465,69453588596499881215299309512085294212212561481280706614134059290066194815556911345681511428177110487,8478221264718500142574253135329856636674677122934104501108709825479699880393437347939986033452531,4660955911744899055984687064985487643701491942593672678782168903736566516537031915048951359199877109901272569,75275363532810277750526503318798192528253591496186,117294695244824060241285802116151211247801257436671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 160949488274049117389635652638432556270133059751879942476650163409572576577923889344243925068493779129187336791991094486159440511008158791969109429203750279295781883199977212426324024521514374713058604301988873020175243717473612327930806198742608093953612418673964428685691509002622832388041977446906966708885796118349149251553836089138936957632109472066264185035639337283014053869043017035677875405780772577031974331619716379287613715751576037533899305824648416132512789205279306574369047199501908726921790434213345539379326635978989489599879637184275678783648868875670651374318176550149025100394438838101657436279905984323766116539681370980496286645898352088374679142531021002586159907397954550600794652457475947324242492106704186682170449892343537288520492857227746436981993140504616290388815712219977728318730228593955481974265746181296694881876164894344631215026962015815286241755563975952520770578614133277909877608948994704329517166815267436598884621138441112883120071696259975099380678588512353690798175695155917705636418672007822413849099420660482733129550893172165653584643492392733414863243343439541230942665782633813602819360148654444149207801228010637237555111630545536534736811961113243593160247188224967688953644411541939031196376330254974457648411697139322757713834893026719217120232503745911300200609062739600627140493409363961964969428484258321578978509057823215686552691766957224015143944739300687944459871170504651230584568149953050767927152519893629091407932400371456582847857459038697345228720151463918167579944656437091360431910350051053968236595880865523297916148751743699944088792641604663838983870521218784549099169172247248595816292550273786813258426633918122468711550660665473509609441608125579152300250155425085423550474944240764222080982458112565119611265208269648849609209363813464006718079471165533243524547194902042416832603170462118180827676537540625414753134391461502118947801703251515692998599501011317418830024859402805683133940970871919840894171438599190143232581976785269842087799020738800103901348696857568698364752181771964045600760956427480497664327122191775180316216083706439764845412437294573528019261428717644709799271644714500024804853510244478807233572341061655330730866196483099412701363406833696165292857905694252493530981440255855488705824621516779368613423140392932779677845017508583809893387685916704406226450473320188106077539766857413753034368549715831631488680911437331389121048325453619914616463101166616974626229632688518797995989268042619415543367108227591558239335334904762218428442314849130333023961695381089250652607701777052581195898681637482408111175637876678065481928241940517229048278145960925387858300808462579909167161016664607341347567103383515324105346867259584446289933720468734774654975784001763062297873599906191140458792699238337362018520946303318833159206116097540655977004743978842745717990300941746469504175366734835520916547203350419670051556954725998780243786769649905858086677874394519903677015717126111810807626085443256677288609599557584162719625514671702874149042858745879165053111832587903246281797347934368358455816698868932329721261311482725681909751194037139626705176665773343307240782990651069966570557195145621959808592647741963408456086140692943193372883550212514068756923974216394212742320415022847231656372150179284375364922008010133663883370499236606071738692195921158170940346025421533546549228)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [75275051164475180414964238389500311670460978046466,38182514128550852567948889961668585324180870516260059582973187079121847818087478989807575583588917795261075531271,1372102919464150566638032043971120785303049,568964344695422248045005745234774616098861152798813718582386283314738861439892909767883482931954853193243,3179279078347841186755238209053,8478221253777267139392585353966690461073018504507587710051307942396453652659549440770621143361054,204715715834702797636837746145348462111,4660955911744899035613329497975120520198512036310045176427794389736977409584412662310110432348450288845301283,30506001937269171051664865461282341,3179183572912907672899575457324,63216369120715583533289219663243418966488380450351,11240697265729331804156592528905054631750051379,9188887149999875255737752459292116464989414970,16415090826825700055770409428463068463292261948,244591987909753951450911032740913129021,1372155427945475073749584751519938380342847,10304702155318300434201795156256320,26043871829302538359198280382490178,4660951431707867745114927614049296666576737380251213771549154986026604252550092461230575126076195667074721351,47371563053654512608840,16714428880702844391774112766699082,3179279078495198955583523268173,350926495292236060458169623517155632719,26044713632156326664020482336892498,1350377356462535007252225498185788515984980,213357807742454971205278007102643152471,131516928048843310453039277896140031488501445785761672165684316302227810752801238950005476676698482266,69453588510943374105776405146229461323533592145489202895599690246835708172882090169683549197923624566,4697654129345215379595180642970088236865622531187152546071372796094070058270166171713523458569043188715202167,82526796136234189499433798305803548293366851255992642382884332878253556436166975876762387756464448304418354472569,22068856286022376611459222729172602,212690516020836410021160769756261557883,536890516939954055188328734989468121161877620713015692140185512629695135567295672199776390459634708720907905585489532,8478221253777267398791292127121865554563739742165606612453209375332260970598412848594729050416766,170161630466852544761167127295084996223,354249402923353676049542225434547627650,63885019202875323758548821272655415945908724573413156905226446581563661480989443947546208992779826943733134370440,6154885262410789754812506545413178521960051613177848866443,19554471393011580143950209517627022,19554471406312863212715522234001041,5199499298584370930953417959058,3179181154470630322318047225491,941986672533550431836393777442716497487520,40751334631021522863924621639522113108888701304488797347751179504014436016,6179716508088760677025459838135804563717844149459906766517,211377615002767224111210369137074527518577978284780528799585460837092978605119170652186296,75275095923867895383048819406291127547997396182714,1802608756779077113044387505854,348948393626979613887627354577908311745,2528961796665547737010429502382711065799048564646084530026808337037311016278558652341066827183872030758208839665313739993648352831170,14767376979867085314798589668501188,568964344695332614980359288165646240375604934166590111556177859112959800855932205631525606492025827468998,167497332071614554076065851949775333064,348932653486757012514218377358037034698,312791155429172772462021069877765897366025159024524687270515083297910256696162158454889065662988988266119155886958286,4842031312568291033950720724318519200392950147437443762085384397427040920321902101337677992648342150827065463103536867031,696978714186151233517111390524638495549145,281815158995067740428888890052562921178,3343374044740971991440527659562923209687894639391894533418265561016042,742368668272982191734012378183550670154698341653423857,40891804031323239267055699486222070,135573841655,167496845283880544941101040687419238137,11240523041157468283663299280961934379961034493,38782482959815115313539482408298238,136925250417936005643586626253348185862,63885019202879971833221124973644554228432483028953517503901450383278644881330824861065772181523548097587204695816,25962722379003040868005932969010953,568963797782551472345251511694655544341896206712475465631209271577651329895330899968990854094098658338586,1408687486448372535547422630763730525274238843462374005986166292549126009148042843352404491234830557606029329109889500168326058452771,26044733439196364627935388213487398,134831242885678234715287371766528832235170915526439,517868495569227777726363206651879460405241404406736693,159517501897453097896885473851262936886,1268706265006981943353786924525320686839608,11062438328061862633807237010286670685571426112,697478645482363508601304989680091145318445523114174283,4660951431434661661452300687552136576560737511418449328372224024172444092502123825104951198280227330659034971,568963797281905065373468515308500677833197711322299628321988797541526850182943114184028364862870368921436,93417856847442610649375149571112669156697632699810944700790290145777763576558414934122670560036081860901763151270948475088976782618371073904,774433390525646679471591346331284885993586953390159476234218337117261127931533930931408005715829851031058124175289176067626616932200880426559353,20991059111330529913298527389739592647609065891672717838194262039789360705164480615956212858484634106698173210547919922505619,117291216078109980071141112796688797679600255412129,26444801136755370048153917356410439486891173220361712394338684793366360633265419220060708097849754812185016692688762758604748,171958756240019701049594725584831622414669282834410772721049137909316963024605605294696686539902491281947607163594064314155247594,2562385147680801049185620214323306668371101114403609589727271223461515992992279258325039006315057990478852173385127012350,249920907624090731299236404614012119039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 121695261988962204668392709653609766267634483346219659155548973765777415134266020954067243534110701724737510090717337237094096066699819090951466363031191851129258816247961766681867953596937777776493626103027135099174799402946188338979418044549226852054730688849631543941651089315627275622500409983275196804437687807739039827764883310328791835548370378603384274616172244495785758473792358396623622915127917675714431485571547276435277779592327808161190385574715256798124934084278255625237638586741916423177756271565071144910701282628750161438741703121060924412096397121873628530446510277848132612182959848949612894954087585635119608139595277296925524973165731289697467870591133252707435420321792874380600914461505172987513033170383702072640436784080023984742949220231004311527070870631568763193600247750153468564248369101091381519712373708717164399319086579968201266232957634268396095871160660873973692456699296904680156918231134419656191374270811012377566862359374035720860219858575700294750370197881695197256594015429191962115450646634003922887728653873706059048375192377361173457597659318786630816794148908508915931435678508692520178086514259592871643773371236795420779113734870945802192150290650850472463703072844008439487802622548140395698210040192382244571998103977753481530858193107106689673223094811828861370468220366039358698936696783810056272540303826563906945470563296733615269283142767930727002237718616558460867889580169819980808019230721316490832619611698393466758667930000879862368500749624021837452093686705726695643013923122905249291175384955121202000081575614477832054612407283246029749389791861323763404878285734977108384298259850315242076474913868384831692973427788666888217921062555203335192483440975449026717648902688418788031679408499002074494507704025552269093920581077302099047670636647433932299920117892674609368961927900731359437847992522364035707484422742698225740490704389637172796010899917186788069244741586951499676239869390227186699115573690423829961918091999929644493540404203919232072019008493460567400652346918330408563480224881290441315118282400108405563211604187221436248886227866427167582061883994503543733538369778503818516957785930516371409499136707932273973042634481329832651046376107295165463929372207950261048250089048154355420531551899596792642049172929882971877711323816073607127568020264824236115216685948229352897373727429508248391197755082185263798984811774061457239448846651017698932583389392541398847408963635152561598653971536084856195060582376270783419350389682286092979375680910728458467622524427835961297524211286224717562581238239907902578223537711884034651323784965668322213801732277707201681997815097831729534591473983352385657131871034261443800012290943617657594193157202561889914364228540319819457524255955775174988268984390676343870058746291658663416903776656811215865273138920834721341798336980821811041387536368961869657609600545789269524656547205766679967878708802552235596185866967445034692114748605515950249555600676052178034927540483977344940491932863797048607111063440466052798262733960544289004031862410157)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2562385145426090077304761492939251540148488702476362280138226924908522130710625820986181529620482704861488436014347298838,69453588600576937229188932096200723009900175710121825489087987276045230085720711749591428737657841703,8478221256761328360054757066742520847485720837397073517621290392114071799085050702602675247228973,1154320875163365297010624036938659954206831,568963797281905065373468596829750666300580963202398774057150361277727289113600528056787314090823947233415,5689296981096835770770873980583554281346002716992608413837,718442059592828641352276335136756261724328800235071657,38483182627592176467145815768183865069555937157150283579263814394779932013532792280336245005577380206679242680503,173312846961858250806173975147224832366810573086723732722330231613082968682615033962073910888929981432092134471348023222710937804,573444107586049192632677819580273230231302967389634676986697797722845944160991610797848289177917922060517,315254232085266467959961352818543296676061079187573741551149210605537744030914647549664713185353446637282814775634154,2308635103375009586993468948763225110096107,4697654129344914986046898397955466382540898655757145980083337964569704349656807632255860561846963322331703545,94535416946565675922567326132891587101284677190558472204021093083375489650828547628271857991831431037355212902427911226403207161140207528196,167496358505978722265632027459172968710,414715563142701476201765220068498856542971626655869748055043254542,4660951425692861404571141246554201974551589234494972721010040893534124871481856001934695117201626242689902918,1154352777203310273735715086635880154147144,780531672904984412735438871344663678452435672660893118703917889503004913958212772395861023131717307835586966033738239730143184587242465392699746,117294962608751839419677506006768442099928513948025,21156353386433230949813298733853389240835326544410179100832711139804756649428576841507848402452004007376872387514282761365907,2582562669242337762428380792506050736676667562315169714027651732947897140337952637350744313246903796025964394445153610145,517868495836836720108730684350308079677021742478502308,4660951425692861481977513700747386801004777767326432044211730000353011618064839909177233933389420907437599156,388068877769407265973053895,87771913553172130732586032687982893878269761483981251530119623736736021566551945498904199351156976072,87771913553172130732889887413735727483319967618649686952609370561428587218376181923840665233257507273,312791306084521058888762478268960290573681568182369686256540339177917953167083541960102728614530012712944938472548826,315254232085235109618858567590240682463213440782732556160317998463713171903806680587193878391045422623617939107064292,164843095365997562055793276340720118246,14273827283148413413031457953532224187858430452,2562387610757090151744218540214033357029572936968995500658523282338152989359490995567957801390311149236167541914951854589,6394115465182778311520568920344406030238864735442027843857734263792436211726082289661002633748299177232982053792325750381247484325234717074504395263]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 861194415260261448359333208322179602367743746337151623679115793301168315035697254870097434964065839522036332951618358109915931173755127400548706672275466929546623823568320295434082259000587638635495031897682745705845085963828971958425166511647482221654555429472016637824721690414181543538797809794245840066363586572404901007982536993175944309973744153620517267525779881571127236568395575054454217456722485963058878196785651950880773522919126247403479822331708200713877218080731247722169602272468670727533888233610000672863111533200757430168956732444990694038241683717110155061911438589654520531836004125494746545625104469567079065894499614941938222782742937759654319728628290505187875072328917033411047933647378710573315276892273500771640795230411193915310526468008144059240982142043577399528473738701397380877095561134607279278233852441395207716121243181641892175292863154817026270412212288158593711137789200178785592142804073456523720790694790461298038959638724178806371319549766575536538094855324903678109413647591064878381713688536306920370403568464222988277366577793973024935474731000338122337298371397583337572863360188412663973317371068380040630391111504766465699982542369077471107185576060946592970435889842645933866158498602002416413840656708928505716632571140064132074389227940794096412035572765742612690788650630560710946435599462981403816712934043696214827809698206884029851516256398645060633249764349044514776645558679152748762036822210095465590833734389297722046626383129728964910549988995849719991989119883115690505759947503226085462194533718161970357900643119960072679295529443925121094163575329825202032044017940609556177851725489724218086258564965695575346757655997558265612531849371145068673521681445442392197070050821119006241847989918484009742472337253236992323811160789847192827938196192254789589426691565677091902858020459207744258964106750866201497658977608709336694549491946158445616961104045887891296846784022835973554513799781347679538816745978913845187387083756898214663913721071065583304533477877452435757528423282737684639493034525551637873419932765766662719232826223368556090684955852815789721435074902151965939799405272820179077025629610174782456467253849341721995053006818301667067781868849522245033930593588145513059989839335158022530658511349956895822116317142834930650838191311251889931081007307865179406839379521879497125527818481208817296655110047453451015768500153021835794153109854238902339078243056411440332751485013563582958545521875462589557222271769359537980637545239990063771241191546620332739209789172375242174851605378072202961723510249634082019935855263116715383372382580317441709443089828711241668043619414394055675479943083626650749636830844449734145056024953916997164427081388456319176153201116140873377090771474425674778092710505950517634921015242892578703661319254978978041577255541939528)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2308643078743004110782889855404146357971461,164843095286766981098711048467621620245,63885019202879971833221124973280096289099388421013563794839739135135504209422898954808824522332576594390480431644,6590926510152864965689669204717122897090905034345414080209606994158407465975363025064428620383439049991129869116409830344638418465777337986216689446502856239666,95279745238762770764836205842386872342342499450437220906983478767572782260913792029977536449321105749640800763276493900749298447621120174656,35038528733493932834603255544444063136858290856703885347393671530050671094272407526644613222281991170872697196994210132240971,20121952922279871530287079330163281,209895912257874665517660783829843397449458510073106030785618014965066788612697,115932666432952737626494869528504290777373272269512016323523394383224226719928635301909697450004228714,4287251065323148511068421817650203044951427008673412641114893310562953700305622126878891022251881294461616876535960152684,10589745516807471870497435597065385971057965722490245908476557016447895353146301325945316286517835330050324952299550358981756421591917165271616432755,1707413168895144855083293501463183653852382946309003282946897479848015721897926174121422166541042033965829722038300303872672585664717370228320890,49820768519341797024802078288672887980947974217763536728009381,75275095923867895301780474880687249519957424777938,522114764616317324754648240155269802426283053872085494866555080470696237032010124214602005488442444387721500118067924,938660316309496854411974133187543889092185678275242182808234719210188143348436871157964946873209634998327205673833213833230868974373196670154784364667448030,980128873604621391886297858921219734121210,991017909346091432382776820951292077452069,47375868976516587858751,2592649582828614749106724226730946781919805585470565179229627198595549160500536885662373678322703753212955795795113782087,568963797081648120675188140448510983221629545226437099729747781104149491282171245472943669376934247246670,315254232085246308890183202210211271522509142326989128253273950140115993710404760676181477425238781073391793855376232,11419359170177009375143014542380980374070537065,315254232085246308890183202210211271522509142326989129898778507461322035865373943233531982407974646706971657203985286,4697654129344914986046898397955466382540898655757145980083338329945113682382537183177068740917718236314839959,94535416946565675922567326132891587101282763312791339498274823631585433729528626745258566457254111465225793918891796385729594283208751557528,4697654129344748103899636381719122565734586727361866178514314613848796861526335465542536373004953652176202655,12677928586863530404365792336499598658764107054239219526562,7871513734663692879229917625338860723505073346833461849003,978689539868401888360247148034666554267817771834261752477505679882429015806177598231740832193195230578455310673746719656368430839258364587912145,289508274567604704673215843074077734552050984976976244304930465398037573381082,1463414912705849014305421949775356663227051500685639021710807580902094170219626975228608500450058209856645538286115247666855630563930207321959423]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2894892019732040328617327089521493480172581124432949394948765135581679435469471669498148999541015267131962544781421871089961044712704595807649016088599346967885859871973589178760858228835467902264818336652787948347271418670876801705676331681736765820479752739636235633427156894736630082995268132057552064295915850626789015042689272753753230246365049324565708398906703078377735484420051389805258124548341592927937522841651565057654599032426371789428219178393457709628432558882503993797871292755436236942392433495755537169707026049194767582923680684642629994361576288671168121333961646966690348367882889045198221410561381533597041452406818590073969236347940008511409201843722884699204047262630034284391312645230292960602904550052087991331994179622155053833920852360177344439653513247103902078757648044266654238794738408311109926761933117088541965236374657898597982620055954826950966109301467331684590967247784286556430368283441671310513883614478801728766495924972505347083555051280987944873464899367378078152446607966948642576247786597879296913284397269897159397408509931234919555538152668116518232043951102954138321537917564594607786868769239438141719680787596524672422067470133246248914814862328189507231529445544514968103494476785321830955796388219150529256985828225724960670769481434848401654301766708036764229095900621775267681427734995589899303531953637200134805922353126037156784887229505124058296485771547686929053567888791746861963534024889972839337491029714722551625791451236265295801069244863227680629710701221047950539087033480109199862548385223763705305982540589632635780038381640453104903449710141769585138115683370450106095223270893352793743615337396135019997562543649266587575931047595455780044525634037206475040299226318004238924583737256635641286998884006748525573957906651634630515527461722532143047337013903971617909413975780730122760539313969612454164356996618168984299270860886892035828353955767982382627105537700947759067695974358769373679233690728954788723549011585917662299345709843189277202870436515350089627846914893287408667690101809487440518669978287244007786508168176102644895071488517399298610393498048855776962465460614679794935793808466306025158155450760936638479974051206788978909287398299090651281315428101572093998709768861259317684175592456928880295616811115094177122868542895911663777314325373298014249297935323805283365730998938841323140291624276443921995686764141626081228293985713054742743139844686724734112862461389148098987380828897509907423203427988338576642975397057256293860861462418494168412601873589453867323322915246824969171457694757841979782773047719346071572345169747028917027152028523260982632185023906831830389834730404501204812325198122319085687950048693613685717651939416053344097009544983343120408635814159057376103687450747870447991697528166062994729278615749912323609627184641664649892789193041824)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [39665940690084158274877346863226109322129347336364105019421852558231011295315518774345491058022903375677614048991305376312337,1305153123558599692064260925845266685197276701481774107,295158683109073492835404105448752594589589015366017723368844072478510859904609449937375682102087656387781431810276527581220154406,1408686131035609394899498917099553516555521640157802502629140695733496408804416479314147290110677486962114428363881815833445987888206,10714344916158707364854726891616901904351848523632091713330998341364681643529093031746434060364948,1154353445468141885176594178883287623150762,41980847012943458302422521087490512160372083303639557436757754568408212028094666450745887043655310105328883003678561040182444,26444821314279186204094613565112471886986191454421800506196923952000226869425513896042036220338519220354360806224522991742130,14583621685022759328786700507224864520835810576004210528126408564383312010395429932160816063795372959228069262159006333739632424323755212,116929319873622233331550524369761807559560845110483,6081636782146215457128494765373020612780455439139133500739,1742410557511275069290526239191369465507160,1774681917084283368381592570472341588045230665773460551936461247011099333564304707386770864164026031293596747478750208078266887155068,1583489533006078351378946958901702350507318180311051664,4313973265184297980170493166226257593100074576641579216402832276172242,212696601199279448834916030362181184979,8807608129509460633406829049041766675237634581200066930457335565836475081908569997836460569375471403001818580,11062291304809432978372384917083054132802661848,1110983392621605205557985542554506195767921347946331202041470603281667454384008693468672091089275281583577,69453588510943374105776405146229461344925954957799650263054738117002937668490137699883091485951897050,422943085929430229801331599084325306256816434526334082901363961308,4242378718261366290348942131595292098393107324911646518756,21238985382532012024682286233312783381392478197574424549569482497011882093710272977888344242203550221502178541073386935791094,37930847780401145720312,526612082580420192597703662954444176885217482062626465383029714425,14538199810093672139757086926207014187629226169805499295923048448016848314002934912150180491898877039968363758731720109900699267712003583]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 21230097062869204452663201096265190728335203772680891728278586304305391929518248855429919629396080334512683001382594227729195144503969793660898905627984343735215707949408484565399077745018543618814401196698038527879274666793437997741319788668088901415828980393868152304585536367671872205840851935661803218145531811742881301508427422324481532687582865868973670062322942336513421230543088602353774982866258692294476704737918308249658717778422413166479317119792011894857594319349360624312485591849846667035215705891395844591449038071080627184041339454950912721391377642610074928585652641631347532604301760445766430755483710417487546410842768829380711870898100671104005471222302661051356631184019115040467412696768401898639750273066350592821984656748683355067081238594288781203912455451472475562604495627163238620879613631073387053429572306858249166272204674288343688353928255661258972098454298880267807282473872020636274787948089759064739505690721421959669963588222149937908403365428804605896637801249336168411936571737997925444685016726368042703734629213707349821013497197836291893042499194373516161287587697834105300083959596785071512355997561651780526032710835041426021714729160997136540168992146226449662266319502822602748856640173884604392689780495960398105426848593477081150211866220569972735647937302313964358886976651906121446577182580374558232888450056589314482522856061383151489894712875909163545306167303335907699195538749881416680520347841831271339174484381946894209952128926408865920959625750796062533167700302078708420646486556863164589397165038798592205975432375323392244986219621441058148373707565228624882942668685560913097983138323751235040423551240417380366070586562671959112876645970250237085541879980375964224082793405345676704284429692644607664639464613329275685867706852170973683307049013116287797804050227646388876068056859163452889581898251573409945086722378988622696592200378839871183281512334933451819873444232718713616805674189325024444148392023846142202801709323047112008352305691521471139322133670444406842341674203912501574609322881558469578769578032732603560613459629971709099127685930481408254596098611411122933055366129636630258372640125899917041637210135424965975134647248520290682173274375528592186831869617445916274798573638806670204367737729592784945115149654184491545295398677637875102822377794333989353734116209312666602560168208208207761589702673468895419898990774213627884257604161461908959625941189897978669205996335238925777036120101151261514818319617824984172147020873483241239270274650887880082672903560992123328339238558148748688603301274859448849964412764051947789593372057225220769872560011809793252128901937813090481032665808788709887543687940724119363865681398137926285829347232744499384019786255617932116122546063406872642505763771886625577507467850307855321072)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [64283603407141026307687759916413372031482645881217783459491380,164843743828624522414027886624747859536,37930559327922571193944,48253119771931322695051972083363008181069725818447947482051152022364186144553966717613311636710136063749439729341,46824911951576170509856393422204621583092612827220427140946651161719254779,69453588510943372405807717485253373740977295214448415538432494238600022170451478636627963738041986952,206045106198705684769835491971134435209,206045106594894857620622780671978155914,276497192415745860703286460513845620621,127969721078116462857927054223584148953841189117178491804108477675315328932071355320534280500255698831,131243521708234492729697040112323498184115159013257371483783457759973119192202597263686647189684203408,6081543993599335139462580708890891181281562057398838669208,742387302418629480360607148948003240980949190365196186,64283603407151257488416447460156789106148316906947662314254237,38182514079275920793190035495924222633863543694049027690478196955840305622833700841010379975091469517196227620783,963794653106788587238783150830546634715061,17201147286443001844329123433721783,154872262983045312566622359407538515900,34388352111407866851261,90622067356071797590697199297899601818310442528703,38182514090475191950930306380956054343242205819411244039560194554000390212138549824012268248546411189272414629826,2308643074605293501922235376073682487357380,1263250449591184176701808762458050636558277,304683694895006758133313478,1399400618393750352799647301891772105371595,310727142806984033635151821,3464723425633085031731266780098590860544467368652295079836735245168591,316485544778872437094876478009353670049202375653645834148050644998135360911334497999864800148568636640416333666824174,312791155337428346965902150810555593646629216996867940452052465607346565016110524367394385362195644152762968672677880,4943192366606341301831133937016955130975455166101440433111722937321692492650940652352262788863825810671690425660138651471304731053501921248528417836549007323135]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2289467168771313429216900921669603855882379985576274787390394440828259963213570350425681299949170091746641741261568014399134964095483331170439633393476968038491288175022513834969863826887671738662742145591327724411335832188173251969776455473573081389504267016428080628647164311017173764568816219333195818429509064523385512178183170392317639338462864008038457557927150537796956710506576521873755658510361447407262911118387632626680597458092919040536031248023626766119471309662437972825691377554817852182357106589280354391376782662658326605114180751801469337321987522917055191258051350361057707750060414483589109667332757343620484648559227993977471709952333884775071071469179064243125959588782006583002218735785045421384899077854742025375062535448125663326143684976024807087564826305833320005352767832509320514561339404102670450810293471846879391454245644609217702553235559406898600713757450177048154258587994387298683680730810184771141513392786421615857512961344158836308127763741361998794605811632202930910271662581327111330572199934348332528108455095348817618097440711559263519282598642684719397435186492716253246870581742676367646912537179432819704336568412004732593698093035765716335097448986028644876903768084413120494516212802613045685752027472804220218887475144885821059153095218965958405286396811839961963691956719985658905823267594421394059214673738932879895585131201628849422239114482843286668374716503732449035164713818828958400880191483381306086234511821416727162134173688708932473757754242262172833362291382642953699035056277493688948588807809192393692060583999200932422355382066135096839703386544491170266874748483084540651856739143709734073413263532145473484550218389894612119192214339898143863985945475141505958186977543343233420919430710962657418182747380450214885139070234956514777193816999252250117179480698421037947713620719521848342211081267672520960280988076154015838124270656289413140581813826203539008258080656879157028756488569925359838959634745128268697662911958392124653251824191727517391087040706263245118237891231921192344482020620682954453637566990182541256022823685379503397756678392156013984066495244483212394202743922845176602971872632561330210101877229100631711371244182795944275569143510533568148357805363394816905157533253495726368981042661845490830507312719771112970123877073173120186259364476829875140570473558050581753323804524627368307523496715897004711382005221462886183890417007133524060279950867431261094088501587383171934617880584355672231991660716966936289255744523180941709742315838074214809037078335516389402441457261448952645896905015435061265957957164758153622737328814749053621365149921654024089558571875220075415462319152892447562624036618439399421979369872300820297447224326488898863099885590705272772177161891514996293937385677430758985523676531367554433799262679844927509824003719793204161731525183318295353836)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1408686130622429229497358408145788539746498055399521042172927269651273947599194111476090452581679279536858936203048887955866456797199,137397567954553696099398336437160070580997610549270,94535325991900229427684483128223519814283040845987702102092894771246624202955797309797331645620447118837206585669979243925366411673068482614,63581030906199297827195315320251753067569938378808,20991059111330529913309722831806660067655080309063598068552860434674423134464379163957800779809887431635355090367505934430299,1408687486448251492584387527115142041251838829131950496356623909061810402421660782484761464258231537402412305725484921803698383990884,69453588510943374773568836848823829452098823581442004598645256845227270766106026966894000390996602996,169713573128990781094062796735105173800230571131449461422374990583029394924692105387450761090856054131099122895642469084257500644174754590924,4599945386497753446085995566160679868927335640906779279919816888072534332894297848890642116176665874565742880593952223446,1399390646506503898248580027377782833033457,310727142806975237542129907,47375868976515513856245,62723560045841860800762,575683852328206625487368524033391023103144439565517210061696364234946782202160333849981684304887343591713,81324306018632736882068563570440250926521932884200789200228585391930547919266002353481189331073510116059196731684,2307763246357019331863099224357,573444107619501397436042957592920687082816638473335748189458693069389788671747198796405758796544157528359,304686055790143162203975976,34401264525765547754670098979402025,170161305997829789632150689120737571147,3228127601840720972179517823575430648245578243021141033057579074684132211502907285563563408309550902016025144217160495447,2582562669242502905528003402289507183693425018063093492146123201041197045565029077312168334923163935695596062296017842541,48253156474634975049141084561083021024988392416036511522682741201991542717177051438333950310000633007538966737294,960870468554843087590405362240141636374753388996112798,651412668053918165800682933627582478819757193429412197914535627044178619313222689415454657647699341527764307504378271,1075146929833856964441678071071667103079569035190363038162152831105340478924599974031866738520822500143549,1075146929833856964441678071071667103079569035190412089996101082066224634979115066827502813498185581965758,304676610985093440596554213,754352616858904142385294895470950399276459639370985961,591068576128544782001157638301156922338005011693743453164964446883377035818966980129855184273808779343628130691691007]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 29192489836236621859012615600635268954571899553206800395791825372087575583751489293509763854883535675044468656825825481708842294937575190198919596021245032771642376588214176297393244902091487867776955120139759461705826082257220441962322716684158306813417863263230369059916326594180659759551687924972152432246282839741658381260364045104325467257735217013831948562645476750648982004985400269189610303942349251971777660196562894289899382165462838935781917240076082639977446881813223228720597865461024710759899605461914763430454440288344440933126202271975912673924741708918775665382717887601699576738460981840433858290807024568835063187113766506844562716242435233996334139724109774010027865384453684999590178051681454609111266871953776412660447652565462462526501016903496743634606736781027001961755932273457249517947539001114368183707108944579262240611658671280648898658144458935067778658485301345705834074760737547081857682954055756236347337371261902965222795149882864725769451884440937355010493281315831309185287168820215283008534405697405758782080911541879662889436922128947056285079454778774378308446093801601445485833385067072754764170365780518363925717743240253734018696720579744774143463534008910934922248021963807119071456077075372840265262039606673271059136894790966912805756641594883318985015678473722148374944483204566992227562046172047128006879360311003581055783005625039169172454998244538995426426831450311694826474957734648130968871106973885693603599069840053709463058925789490858634819623458179877981271773280355945861217722155624913970397314425538626619756198328921627374040536046632803603395253228965050903577867518898410944134127657172779021389277474568378474659177589581607840351675823737298514316931259553934582831413603742382758530515729194227853698594463803883701627742557698321428753103631789505299488116765458139824268533395992589129811543573521986416285511087993115977649003963153080691778338595420619673158470938477117083509346107391724455552603198951303786612889054199450898526755548884512835381331972899768999216952980625751678825415668022991801797675703283540732022340928091896805288863997488008854046044536961525962180998156099051782644918159807125396415442408610036530640721757366759200389391308052529338251163383588935075454022581942184685508166084405707123831448694609162399102589466674891644105104526246144545988472513433066962984832244294468414225375323323587561673711380903439822209648788011780621994516824104041298092425167544298067832777292047180754274167576139432463701270265407172824556393969171063181673885915247256123161626836628319273788551134127132131113786436983788399117504734817257790373772689808858110789348009947066257275276342419269607179445886809242709569218015989697323206682532309697692244937719350730778926294673442942878766161362712910839324975805810937761992615242639307047624)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [136925250427841943810283536641497281026,957884988493916316911934755699543353895811852515455493,42588909831962894107635063565666956794527744898589250449617424,90623450002274106489331927362997375472878912057910,50623747172829768610675276428849714758742094243497532621369974,568963797281905065373468515295835586681193591505828478936292094140994359575756071810175414809516449051310,1075147476746760331226419561640654075713328842633057777916831170362804676267976747170453535752579738350277,1742413216373330788728028773611041418949322,634614708173144301066207566771991271040679429161792206,3228128833153414622946009274148605640932040342212712556267659780565462868443799326263788447552388339388267207677498733275,316485544778872437094609479630360879569779661499921778099354080364018180726091227656861417351537878741912625250153277,4660953671999422604110912748818633144825453430185540837523269706986544514621048560182875906407674072797393735,38633489352889701793775571243940537056857868835439670178143808635262185256161498318723913579141075371012879659849,1774680562993561529831234690925144868818242730529204405566982808751521280840707620107623103665358780705561215469635210724028239164249,4313904149774923343586097004190405477468982070019325278621140899115872,394058244478024068043817214624954883527853370092140172945686143463953514921157840450583288625306051308529541751878517,119468937983320568164949698270536969615990473224629598519527276558115078625590395051666446576349996400044558139333670699416923047606238688138,21238985384997493239737598540421038103567862241888752106570916226237562958128250167338493468644294899095951451084956624860123,957901795896550120735932939584317194305410602793219040,21238985383766180546100268603746041924751229816221653682944011265867286580844102382113478458025489721434475400868162124755960,252570601079918058970196122740383724537,42744459466941664506133896270349631690457115423231567704840665119438062942693826820764456915548544498376641547743438865555357068378913981126927294631365830055670783]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9320249081628250005202318502590925158187497323256418392283876832054444079108210195635282216516481223662569726250637000493600455925837574015411209032661476813739562156075034967299560552564966993964094443071895015484418451159458845109647615803245243168997662344193959213364114101204186849586804700737471088488691828963741173302200388588962828899309850879685439155293762004172110039545598139582984998147429584316776743696173840897503257554277534363843768882903018745466277955367704748075728883063152699700539097747504469267622635280354257576254067215615181730466789671319272627303306053436003386667452956546210414875722314679273268880399728275538898568209254230429516552933269437369430870602578203133228300086370684846942231807227612214554252843477124366966113400784408197599551124554532809043433754262378350742078136121568855157765006952556451936572369081544164930962237073961775155266396737477297168172962533581862701369824362840454670957499385488226997999806161175802357442397239350873837484215580603155698385614527916084346372975934552703680031030873591691972709635125498896640866377868351398513569717376876737889269979273709220479027506559299220888521729548271239951514207513948050805098103875514027413653136662961738129383909226780846718768135253619248883135968937187998450028037822905346982142445981889205932021164133372073767024707983329528878542656477108238657286402120426735913101988384202881061958323935516150737792564828093512971675127226028566663179911827362859901566652384776709676638206047365531781204929958794849108168222658606426729182911025931243828630381084459776506550911227453270665181046294164503747906099692835971627701303956374959270791362133843885340071596441289519684530492178378134442883476376772354874888447479960600855039129431845518699763672974296044536651663974726887410779558636648357047433370963077063384912000168659123663194666519499974447203455857999979796748772767653578163808058933127528945602635565654776738492344572118533853941686625536036791111298149013139093464514212965135221633145289730830913091262715705251048560838584082514116923785336511722531471681749455568615742956960361883239325722100166521129914196461361699300808284971169912919904402831314184974253881455968587318743204364710812845419861102821576574182095329546624420130527773369768765349472513864456896785258854756901071197221602183834912608451132018019141821901481612098991392389606857696416143138169772657635880735381846247496267255748563847133366428656959016452514201076386444619540350661985739080551575141023989587364788176543162100463818956814788375908686186282120281817284383739815290500634195404805208358626075418767999735231566798342142276450037737714249284325821204520832677950521604948653521310125835227955569695761754721021596264548161332276338992053902979106955271653112)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2592649582979270086193880444793218008392484108425494834343751375227940253527068270812651980975387257106968517858037969953,117293223237729331958773604885836222712803345151016,87771913553172130732586032687982893878269762023455599779151546148327334884017155567613428036815402031,131243521708234492729697030160115613168892704491011113056323477164056785477075913482597351164968285244,16020937708524718350793094501967237935655528945141295921662614713957675208722331904494634698650685,173312846941672110506683628515783826229736245939876704616334305328432997969454713612726404423495608138781733310143977743481680958,21156353388898712256613034075956120085576579624627094410629872454188057868905231186741746358820371681964437762685464029017166,21156353388898712164868606938598084884274819210249682827008390410605353431136712836588385796941107378791480614009325146453084,1774681917084283368380991251826720794731280769311609999727649260187152450585390557910837654828923993078882971764770648072067911627896,697478645482363502619211111082587784762485428009612417,4716002118820282360486826966399130351289491963071022167844844121725833441861870256441575279219810777247626461,4716002118272668675992523009589948476357480981616577790069645209241647909241567160708561445943931051188532448,21238985383766180546100270517590426109886845900777615226099292535283856109904889993340917346974197014328843086995502217147667,10393241725599221924233595068595305114363540758,21156353386433230949813295452242954660476111674236916723622712021665539956430249403581387024552647025442220628570034734740766,167497332061711025497335213353482368288,35450227290981043360869295175907785634257750591754753340782788995595744570,131516994810661393485959106923977277512613124661230417518383435070805376620915181960441652030879151422,131516994810661393485959106923977277512613124661230417518383435070805376620915181960441652030879151426,70000501414310158847266967800822214939001349053587552721244740144554887726361599540599455897008321863,8825956118437381205499715616122649455684387713741716633681023538198416533250735905861929886673663105477752275,8825951638127077081743812273637726383771863271911051641670014919823224756544613605947344286454991117730559461,72302232522239027002335817589960824983201135472985875254755883617215334911439346475153863362074019762298664629753,204324905969684192760307686616699612173544879676015999270816849970174162055113881547288901471990619674490367726314473232602756219002708669951]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 259428451807929725677431462444947501609523523035847794892691645607332803811787836922372297191801496131525417728988853145684962143321914288698411411129250201112205370217003933121363538776983019948695839530372427228537905180216688192488766355858378093680089856508059834994096864497156467118125977807952745895168936419787965174582894150222553731146127100980461359882860423762220391335495988380835734182514032943006729534319666585865952968690801598590964180584156065747942104298463723551326219225484799840516002068885597638340592026497674111002429848334511942455050364644114492784730521330092307805509761593269051077323034290510770190416100615746493250549505778108301893125756147508741091299530227594402558081796433470270429252108507669819109706877341429707446682537918167865840452665609150034143937970839568657015967740887999743045137223728050760752222589432141140692429081883058066221123245256933699889785344659660026110507405810394917276520946760507127007574196775418857305037949053607386470859799252241579919926884755018251556233535764301273892569106624403840685031907533526837682685046289429698887800372276212339669404363822653684325047863530648859516901028170080261967116851451911276936081353077691393908155133809658221073401108051776507158614218472532250794787924505958114025880599284002380660345598253416677051369240871043350197160167785120895421729120562333505207836939320440515346814625044251711141946736231178297554689316298279629449838958300748341113767402132873977554315323646581186171091382817742522952595229219611492830671057585055670062327655857766573054771435270027945277167219840228621667096206007367424221252447949541829118856159028515478037995907863606955601380177191665823745888195135779710499736226867603579831042844093288847432375263275102833085274188296933034830359892385593925665584613725424960886184695164288013212214289815459900974954000594661692139852782612228824713769413865085712051375241050363150929300776122501979872818812630890394376285062410234439719642676383144483285404316617770321992949441931542172044126124865311320432038599495146367888766741925724760961680387186002740248138330524258224881305310176274693089894887353685788532706938113055835966079640718630461557577455965087700594192665229558739044922924617395271380720217996788367473957976886447705215774488118683503200530499153047142187797524979995599597488437132804667198628715788809959241911195682276930850850434637656849123766475444653134183298584111325797308231821404301888691907565756267847310722036807873176781991887184553877769086036749219284210697214035755794156854145560031781540484021501291577764585403190471748931964254147346598206388434502519167590325817188515915114823628314680331553549765261318871513103628109926430877920187074502868890654482257940150063809466699617108144289589540016395531584968)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1034939117892732830431705695597076135245027466400147059802655291027265367527779322419046627070,115709622085,41383093264632978189759943852693601860199296308356230547027870,69453588535388801925472230871073680014794139588116822246007779118295361883018197872967270369775957981,48253119771931322695051972083363104532753614530282685015401705241531278159426495512568621633079840679738539620318,69453588535388801925472230871073680014794139588113825071525022769135855676347504955564710966113449961,171958756240019701049594725579089588566810581894388256389618048683170674816889881725556472337201562307882211120909299185751275519]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 522264603881542443958061676791512716296543958765294280495029197953366027659543119253384701505213151593802135933161969888645328706158764323073992399337506041352341266719770583422287184747922217370131356022538037874743816227618680675279962535014319217643685384508904314783265321975500079999049308826695723934769857794610974040422327181566764628958831832122634727767294163737929257470742606232781855916291263453511178805712399723417834640075495630564036992670361766054588039014132047376612101360817229931746544736777870220947244084839367444192872635089762521181646309858814978235314206662914179474935824871056780396569528380624178960688522144903380564777805180970922943941797760268463709945162616345434833782420351391161277089247911280052839518075819060835146518438008872622843451169258544395136768102687469464769281878664513454288055724823610994611180492109534329102972885618952352349029374130974076498480877261177840583339162030489121192246413657907724043257368852977211890728194502916290995465804806917495155817406246776380021866599031027128305348003245912751170555059895554417064429283676603849401724472868421335471305176113838837237483550303606213968874022325634302826781256293310085510840480174590304849600268754964759209328201703103384582435506784771750058428288571867810982569095959701526940894930381455255821617687735822602901804697997207599827629387440687947782226520106925365584980599513320221779967332616822569199891460530341270839889862690043179900492225471378434808503113060123660284577394160896191138342278651778538301175418137098232487873672065815915967768776325139352257978993501647704238795060496582679259905805427334486996811811802972674937468969224106551869825690124863484723318335567084816540030280962439375255381988091060024381009127395296968122680728997273369963503970867090742425050966515557277256098020185684936991487387961187627091716915703067864861655595719158079808271820800472522012160169242548556603294201665192247399022568001813586559071095843728033847406228879535560678152209414031381293570858647919299746945924862833612209138564756980609110992731222129759402452308697843793010493152381521832480605329387621293013873264491281256026019701362487017894980806781039554542778282777539844143768286985444156355414446027869625338045681686026822850225459676305000347033344637563609590397434042243015482522903230588189978333102413688606161230776497836367051559593171424176371443570201661162720934351584556616880577848286123431962329947434993031698957156660314684137556500176080741563470177193636853080174869062185196055353689228268991356414978515976311969854629104952350603147081466696678480643725213763810314274876262563946895163758808022522049319474740783901366999116770229626140540953387159284243082383306245886292639131120944665617319984769693018084)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [435152680783744239211711722006773785906014297886835102018218877769344398964748,1034939118256998090825561148987318277260687601205176912691572916704181870743021587733252519949,568963797081648126644463478142517353492562125102973191124756224870869701798456151614234107026089860773915,38182514079275920993438820113509542858396828660927803178955310046641509106305064034778261589457423587951216015680,8478221253777267443270833031103115654419691009941385925482347729632113068690689044327568607656260,568963797815958864843874860246134512653700547456909594349396239572644092388019212963195912537083710912858,46362007423996309018537659042187781712471987454008524498973908365556816862336062732048569000992956420054537492517246266882495,1034939117892732834957926325552782194458878606930409089841496205671248768739238895202076834253,131243521708234492729697030159453005045121799022716830035910303135201066297745579377201954481202379228,26444821314279186204094613565913524062962286110843091492204970373174764701431476470612531326474261841221955355879587786635773,29682063748625653001675753376157017685091875974705516910587171603615691664734043519462495110358505450877415526909533301717178468622675438855647661759366387799620504219434465791]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1246594091241847117415251997066319345274758446868327714627570984050084961033013992779335765715793650700123007792697406711910065112731077934658178228521081802101156582525952765899422131267106001446671348315331668919919867725518541830809370245364128972023184503621784596937292206915126428891780346797815458153170094945456411330627849101463394986856065402729785399264370084527411703336378186841406884388489211256210969282257303499805796085545192148683271067315233284739179365371017672606677120501000186323028408552557017168023353419420524320390966235634406263315595184361414746408008588005037797421040445697884270604358225009382829654772369949550029231568890170369631525850130662306879246560798574189154279341043542836197765958332183355714708993180358832242655380127359467285261759215687802409314870278561569710006336372332178253965469292271564430452901550082666900974808640629393330960659475636026525704149746485852769941902023870674020494305185599241288887902201027986500727988589490507934858504276653561196730430299822744668257502084691641410126732612405563705874271265816045961164917410339646987067565840797991889443589520912485642576523533508357265324506658769879127199285125979813791278541556890211084320067951310183679679633525135227825394893634837124643194558558622084557868092246883160870809067160558164459586560317937621506283467968356902576844089866649390463687179088678990854785836983336041210852285568823226292490397921929043338976587239540071804280774268640428334173891042312472174279779864394243205355151360305367683942555211076408673978856326211201900747823782136286751362183311873140106765586023814120845319245329473755396015942775287378697636909889478538115573506432536495408610082040783376766760611140460418090515415286223622925024853714331866729658921371494827959391142594120181942665096658454318254210843227579265319009044411175947660529784264863236364516916922559619019829389005629724227004723319098090637246794441251775770099655771730378559711607724930821060044220591293672747924875947345519584313899019159258610645673596671874086269238699173795462203959961354643907036522480327025407768644206649083131966918754721017885906347046642940839471454470174326419813093593677355242346189357293259631496393038421513932902091471099311759595758978510311690847817898433965350791292615885560422873380193430618297148312971001269810907047989549642041496906609681205186762270171660737507592925715928793174146977948332085186844001188985536428846935000645954263696381407704814401285153825602787106716190521719609414189522686894752981882921626542971585761398735228569281050675045666287396760091065752444073069577461865877226665950537331012777132259885453616082180264521045983647512181888609593249587305917821302462329487525478437786292040617665149773660821755900576996135770686871387593061713818753136071815245160994061658850735283851197801888540190967860704)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126335341539640238089807814295934497291343577687536378394370528231330419871239020143033301,303082807254493345260005144928639531990,1023778252741565632822899702773044171239086309555420123,11195665625187754118371030811754408379378940893,30830530399284352705286530546449375,2069001871613459173593639282677774916893664,4753999269073784573876213431265,114988526297925576913199730438395935715,281815159173333524528423154010167720932,4991675296792387605841491704805,76562253588659194620176958774005084380834768150656526198598216857357713651837867510282330638917942246,719027515827586094961344779779955866650785890496148282370275525797276021071838119787904087805825430698983,18323786499961950034672765786601739606269520402858697362854039469883960901599928819667557121833960,150108459007688294684150470396809214388577680546636840700577447065567970899302185167963358341729139689,147926982200271610308220458097845884176659653478395841681835556376805374700019380798513790715223915498,18057492944370125083208588345213775108304867950901663486353946182492224586791627270597987531275243,134472423808343525672186717381100619281996276284396,126335341539640234997582806473025582340935004732698461039740519591366033417077110853450734,6484280240292991399769839099529536129004717650283375054090986160962543,5278679097571677947133996219376,135618023157811458661170221111695280600827018679480230655229633732194759684131719959356561277432478705,69453588510943375077318363350528009394575821065454044116642347655676446192768250433131464632616205298,9927283449540129013925380394377494587791940494500220301247852239496841369845215389619880561103117373017734131,265862475865002155865607695309296090100,40242806535669791468540917581396981,696978715322273208258412663338382350367734,25151990502776707549752960349846521,26936109643867417779956117622111227,1857988188032054077900933772568177726534982972134923605069158810238761727083859941967180381183]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 25637855952095081473368903313527983054976467310324047064920195558655225848504712474291772621575074315046704563782489905252558819288563191778033855922463391534569631093333347661272622590523877871457174220979407586004657110022045653731535809844604279447455321122961679529439288745163898003095118274160214550973480287291712422182718886122383594280326294619586451274148105516335000806407779060166433728347450675481836098795084504710030301045450678562201721774688772642128959670177764440577057594610356487175708002979573465947563518244732030977534750573748406001647930908110248356760726552281349752629994319812328011515938114395933781147812537133952823490521928417441925285009304322374630685769709660302662924455577936273542777802955990820842499767621007575107136077970886169229748361902951440851486388529659950539890108972305630124409075260561216246301577951941326200201708287558094265733206487645127510537776617386210226732571842968500522041729807590581870534113663298685418724571517673621216519128022435727536857193015618316978697482272240148121515222506594880419757375866706965691829218573731891024899804156836796898903209267322770296708243147245118248223458874833623934171500278271052724019363425176861849638184583219719097972863822116935054072071559738633682302445652506883472296438480828108719756922888459054493683705035462780687107319144024775454757321536638840127304607187169401999960509051256441384569046878984076496406662753143331707219417839196744876459654150237506126477287704340692126006370790278061061082008800969232932308996816658833659851580890197027906107290508525249261506495715546339192582285007842536016801711505916686377469473331233538211427400370542903254123022298285800923955569674305848918436524518286128754040547310593211999956458264984410983121567594242248594324186489309456114755129983430044640047682725055560088723388597470732446937663608100439907254181819832047623967476406226344511792883648860145325535380441088268099214170395119659723400066393771566010219905026191580285813822084397875619391361367474096907138201938761270411382207383641377322320295426181591501513182249067735973687242450149737367230764751737008715993612300010777719445729008580849964037720344337776316749263481545249480024790335726669820924852221237631732784256537650090703174513226318998303181897185005008471380345758427491119649979522670327995576316474861345772911626278359863344923513901461366193368830076686040356019464328241463961075873940213792726673083179390960862898629754169197895305836445152111602587819332615980528670275135819919273211205445572898437158582468155157541383827799576274741209136230848021525057838054277731566004282474645375207597520702667005138776553146229688738705984906965620150455116788498415736637021510487203984382789445254771661828880675867403633312084576608653961959873807110781270807485483672994676412550663788936432173748597108880275529200065808)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3763488853012987520906568317958,117291216078104662023154841843855273988091443002398,1069699889406013868998261849124,1486409877147907927196495103754901710289958,22068044119972070678404813124025384,10544838505996790873140854002720035670525072782712800295980,25802931518892483398541238903881584570118325487747303835064199228862692241333260172333,1644360053834075383029894745736218262584367,1303829360195610735446802823388475048655286693993370604707344853787310930325786419049042918451,23853213104339695100575195242544180,30506011840789780032247877854739510,760289800081319089916120112205655071759705444489092550627762256964,3008968732641193749829802196127006364211188336143393230135062510557085106944130122,27423036036831769076487460338383948,3763492480381030438511077407824,4991683760158820860556136332370,76562253588659194620176958774005084380834768150656531679541621732848338696142505261571452975582395479,25963197756447100751516811624725600,281811183622982011441178835392545438817,2418022518826199347032165207076029689398730645680945892814462375846172828036583595281178372721160569250234635008220281158140296281260,281816538654496022417107622021683231920,281816538773337057115110561200664231092,126335402425901581114023886932854106171241415034281102471117086731793804968723082486332597,252563705030939839641123597313348877495,282480259840117746647797676485285166264,10397712945570617615941737457233477653778472576532402683065,3453610357190329191042251307792100747430571297092993080641968818139432851044089018,180786690887019920381739585985157643451,3268310416200443119517873323197,135891329296598717175618032847576911979764309790372710652024355264370001562558517389221290328222907584,43242859928264339102089824987954370,204715715834672573900997509266607881411,303083537579707492335030861186820488393,2482865657495113662605295542835860522417355,3288098111949878052395382521045,204715716399240931513455381263373745367,229791142752908033140613745687307895809232252140069253598984315822586501110230942871305435,2562256861706202136900924442993132492528119088540840729950246664601332472637948255802680374660424234763228457900286434654975034506465,1034939118742739422631006964012487969384644475505113623552044769591136944763233294020077796579,9101171472046419716939565430394243344487158141126730440748700385822733839835057881153525884723241721815743716,3169277632975053031883506990310,40891843652659822492663888360488172,38944762046103104120243892710259949,2482854357028789677329333220856673905949935,21696115886713367581569410883856090192613504910596813965343988,158194359307965938592297879484937714934,877076629774086410166747934271788569830662515753605264844727106807,2009122807885328968551752281799727373204729,1034939118499831702350685057844428106698680049848627023793088097062814460944287993308616178938,212681753366174292251022960771222519036,8478221264719592908694559502367266145778783112161377980314639636429480043095675080956417493024001,1034939117892732848524219558042950936743655997949172547616570273878158406097077891054109310210,4912451969686253841373817519364,3763492480380742175149576862981,227291958567882206905334010417612090434198846155006323635357481678833805362978241838103815,4991680133380983646120796536072,29856964820279729855037263085747465,3479275619725248328994404160306048305324997899,9247948663688478072546141668382112200593852627163682724028867043901435283720357272612651616856711712500923662,66690577303360200516638482261790904947753847081882024176368911,247184888024271862236037350967169041285642165253040395849211076646057705895616600471026962,1263271719916741504847717972698755879943443,13069553034742291292196923496931323401928383117491194412308,204632709733331668595484455248590324832108215876885,7117972282280935429706304883789974131419868587424793552955939381132566,170097539391628649598458890182258317919737067638850968022111148206707576660981269255011607,4991683760158784831758849031448,303082807254484882779267769953964801305,25962752094399687247799226939227418,42269779647145509667787327188385051,41944954086775486953834833275763997,30830530399283614961624373072936222,960848545539514261242746006514462271679170319543811368,64483955423885775399308002766245937186956815278159212182617409,24989711411647998040291584386448707,351589567648702632738011704351084690756,273049946046592025407236378964715941688771194261543436916065938618570826056316930765667655,30506011848043778158188784126803272,64482802993226085842060591751084832306975704864003085291339099,26045664432970640455893765496946087,5890394356696716389032973088936317175820171067739196034904536133871792007485744247536564755388415411363102120,851172455649549119545165592867700270183371868643947465965576699344874191536043955616226730653003198610857,1307903432148279707619339782170101204836404616350301794269145437876355171303351529161120398762,154933491898738297776333341004646283102277042126255,335784043641187618436731361051609754565185459201505945284788304817462741027427012084154260105434395784247939726706496673291550190,1146386514757125620580522946845263185300671244427027715024482333186169322472206722076093805385442527470719139770969300440074918491602467753672191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2303119217000252356414206551483669095927396869264115303308108623584336953275384353350468344826020797671577446567008445791783191624430991282454952454967451074352922798280602543033947034517539985430630387508587539891706964670913912175584217555761057344198554992162401935892204877811318474606193736931121651528810952892001528625731215858903316222551705637056134746389820727915816735270195256264774924899972451183111090384285523212353351506913613475248393037523655928239410802248207288342200860093053573858446551160155516438261421669816454289688361082498549924512970634964186057963161236642207331948483815157214273612744933957519839598554647053395610275726466363754993328874605304819162034307564273832475976279457680655057827080043567643900071743489170187981637394636336474373701276118819656091552284801023184565003040546266085204235805632623712731367279919431753073980047051696615173240564066850274215730623029785722395819412052004677966169648783618190137113443894536070688619531527794270815744899245525770984420094264122204029062888195875789547322359837217790478373397690087006732531050288291917324822151220978967565193331256987311852818794859894457709554610406885411908884931850686429278767688470892084815186545965573357788952602183075222030568970264568612502250493951991373555039246941882098103286716156247184309108978894781764263410526537072965463365603223421478327441230058981364928295788659951952695050692240087307473934452826079589550903452313924964812058223388231065411709994590111862798258105052533305956041844341815862495035659918574494878735073375248685099185000018558449993030203981024897468979957294758412313813111526136664983232628815087470981704396546020084918588126464606093583675507429329326652954059238730127118216956515698875703686346797223800659159328003854196043807360568136438723956796044066652287303245224601018986732985315488550565583499774258830356131651779227945031518276334911309553033531866305636476255586957645566360842977490496730912615096201557302538258320265641374538302866860465442124914406192391520699044121251246846650132481095487158609480175739334396698549836911521627884917588759151560982920370206544758215122071988370301306371180784136966073137900659428176409200191764855406508228982894405721388215437020550206622283834820955478646695368262569012531152364809179740894837171894254726988855656474264878498391527350846490080724063980211602903848969461525224850649452910998667801310338761889845801224890786119552218667954969702091829056585010921669348118155575232521928394546815455613097451457349054446433960888170738188917221536401278096923855275613272964545155749921542466552678909947982963526669222437787232132126297663233371241664462405111571465993387089589507488449833927629808590936880739300143630821888531193159157141867228733015057470441851375805828539939037302565488418543435382574180371208205361414328457679245622407012621756606725941015933056308372363294196082099411579665105634460989890439413754194415113546671999906880731001564535898432072394679179899737679064831879099730747790825971972638915663373783672539276812387870543016821722842801356956188342723487981820428020142709328179326805271110120101124543448952897403898895137368937778398557377831850127271332931453837984136498801680058842365249307126869381196495846452980112842966357393932)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1047162827177569240103929191898048958867985469665724207418881938054779391225217966745120260057,18724569263683252574051258657250359139592661241332193273802853506195376064715890914594016404750303,68632735359845836528250617514160435671892268754084971547101747803028588554815193784915151564944490475,14185311617865065266541260776804431952574130081936890118583406944530466743615955976779955052265459,159656180682163050246501430025060278927903276823518526778496207934560047788732283965521908,29858886215653606488985167549874165,135618023157807479528903316880071547622178593021413827467230685891289656495077439313799374694386876406,1625073151568660973825759260963293486835029836021277395523646248998352849545984010821612047499113036860555105074282718269438262393566978501623807]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 14323191555469823528459127595717299051048731668593041712889357689368816221341794469510790005435490416194484855027576953910968993195447179366786649293812097293829857605645695954857501179947029523870021631239522305639347180703537132961926971695229348878040102384689682944069378878061194288470290867861634193017530568761097939913662249639308518804149441564233727001263472687842148203748541100108895214086230106691225435616345314443996509429336973099958330784998559492050321241805621382903165036291517642839048308549957525644880509879585766897504599944594561565242142898808772327285602803147018812983333909359377958616976120238601683582905553983259957797516440148417070042138814572539151976199792712688584449154832805397713166274146565753664952634855915630059397697827766096193520072563940990675313226196368807543113043565289046656045694591747999191823650581664337708267851884829631103980122402778266936757854459985057752991228369644034347120789217083561211039310569907993902626900379563467683451039480349527656012921133434338179131893158744893674600568836493843784720072127177912091493070484693894243295257806199763680276476904269102306645253993560432396107860385565278068206510998282418448663513925090678723283634890846993333689984351139404049662316882418796445605941997515446158615506037477195029710193910596475186749201088535477246340285278450885313900229349991661057332950855743732820203309298354220930445544886036314538494865281773453294638422481341262480023999459226660728526102828058829895371122538924158129010071548357884922159688910439345400338350792385782180937440382003951087746581211914646857024230533044942604247637883381476896225857428143255595333612008308543492253737797478897349093375681588601166779327228483654797592513254530085429177559190351824599332009479426315196588655447161548717372000927327857446835150746088567134242921274019110128477054933976805791918216598714487708541064230755124400185401660755726430074038054335972859194554759413106124097215568139651083118298110007306266562985078944140605204025127328025150714023442018228583881684202691253958947441414636337655308519028974428768549702283082127570521270750688724494947653109322096169961935392857481084427723098952696961237994564360112728052649749956352252587935765535205871478037128636501260087581045752201633453608234918998833275614247944784731681485993977621255473405244510750352967239267237917569978004394591577757934153937571934751825687664150442890471489305169821759657446307909972384511636319997889883861191216403114506310529186384430170683368107088891254648374950482048542206563438063927678441437854157594192948015771620541793477626069317211404412811953863367386194859698762300722101166495489277617397035851030645409986316973263104865732049501939422416291162449710324443495612189193446573624682310987704)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [159656180682163050246501430025060278927903276466706603602006237669988555426358499869835657,16855295412766324353026188363610184046614762153458307204783342867203126002025113719834930431181196,219335195448358231547054783704747590029,159656180682163050246501430025060278927903275842138731406880625552103790527944940761235951,204330221349394697240679596929328219108590733374601574936074374179767358438943614404508340636339810627445539725635184012728012091544859427327]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 84532696211593789529279836776739067797869925462017735923508558374116439023296940211076117275763894443999501159648285094783840387023901141371086079914889793433230766578141634785009339673565713092491677920997060707828590505399258789766137477010786410528442258740220588638635554146898534493277601056936967286280197947427143961673418008274816555543828521252248753518585619724786680210172928875226611585795354167771904746958750091706862084074818152392001640812329037115189406788307664702599366045601506147098408886671147810540439922544314004989392039621683966792332647350692492805019599582519722672073278216333488700260065900646431836898244618888778986580567306393059970376369604750329047865413445001742262664498865586564773701254303572903462889077995333425613662783163778314860281760772748675248509688468136078879533358962021843248711071668419192765830541803378824717925499434719506316188929478160193346619694397252278023435343982403317974558408622933139198659051835009440384507405075284430053267208759157756663889489255554493863135828915803319829670426950936024757921654153886315779288259074432595400612321795227410237769190017749808543829496203674568041946619142634999611032521564861292662212214868062602257313866972402284450015124255931004611743683671977482478253044710264647859479265057515916772921749955287831728152386893013349764086519189403818376297099037965905550170436541323723412087785707039443690967755827478960366539972539117581308009638058711192337126895574500403011623105066230289547003729767668497318407475955222516853037153723532304283106242106693765457547929701190429894717381166277558002823670271627848977376936621388195428632162841642961912438859997809294663718088071048064677591221858685021028594096779724496489337660693855063202832792155517199282734085966937195309140000808185300309414785766792349014413635094088647771417559909105207870434188744110423537224705132118490020221312994197451423442705208705798736288613532664070495938149905681725516031451631372758557847872495912334580327083649160510876324432664611465666812959866651986964522378975750682363183282186397358881919102460156306849424289915092930361918997156040746900230700280432284218590387023606698343638503894152955774289345421666917784494393219531312795949979587809863412113061030162641002742697114599224317982766838033894581441070364818602753062643739814699494748146982123737597911351134302265787636851425379932078885864281919833129120774785874067705750043581146564106002339421331016045125411011250557493263886011961383685943895602169403658115565695850218366989576598885131316607250839448075995595490236158934711347762974807223327291233548674944579662043149101105988791343932719847733079665507393022278922968284836834002488190565039242209828670986872962626764296394567108582182192)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [24978190467495476760430668757238696766329668146,1034939117892732819577080914890752009353878038954563650260458238761836310729139922556470542904,1503458885876390371901110500852594108438324606607190403995947856433186699304779012526814904889,1503458885876390371901110500852594108438324606607190403995947856433186699304779012526814904890,8478221253777267139380824888336595120146684248638862376136108754385083137442083790665094153749122,8478221253777267139380824888336595120146684248638862376125217060187621536779509995613157010293379,1047162827177628525653618697790105827212309917874545081651030746023567593508230018267495907973,9247955383469784257010539413031944808499657719023990903823137726379353241356341990608038188043832358646956678,1034939117892732805100198350627025771502280792070173629898097785637717662873776116516482302599,1137859782614925121370965467956758823654845613676862487879815670002668611109540645909558077305869874348680,8478221253777267139380824888336595120146684314498145595996015912411125613468509069574543331410569,5541661620029094420158990075881393986931888807127124024022962210369451826366078786080459030397507671334961802,138898899244981997111905223568430736044482002444020005838759942596002176117243911775762768841073083019,1184894422200569370757292774138192276500088152515056278317840720817761457821336666499577090780169232302732,146827683122313452690643592820158670742805336118053082674604061749352959535725418481626297790508417677,75759287204082110081181060800793585542645810141313461696814401985881414243499088429144228027466751285887431197326,126335341539640234997582806473025582340935004732698461039578260314536820053685532843164305,20991059103942352183794141870494011770242486712011705628218569192841776393786587618706258154865104883026431250250401249870482,1034939117892732805100198350627025771502280792070173629895439248516509416521286806606916469396,1034939117892732805100198350627025771502286787151094239617537075937114591433661306681837077141,8478221253777267139380824888336593473838608865446017374936141471690931427473253071771079077380760,55317535860915013044543529718505333960320846361456848898297323595042594044507665173129156921734776641768306885273,8478221253777267139380824888336593473838608907360057768782877412111016359792366666106658208465562,8478221253777267139380824888336593473838069346197880148717785887845880923170982220580633584976539,1034939117892732805100198350627025570536939558770265792836889884803382190745611202926324335260,126335341539640234997582806473025582346922046190024504843350618124442219990139748464312989,1110982845708791469352306451377765454286127813429807388301967426153693928724863897370052293743357844374174,8478221253777267139380824888336593473838069346197880193313826449880970608645977233923065405096607,1110982845708791469352306451372337699914404052179530267472273118857169980628169759558394191825727867962016,1110982845708758872300775971906877846483476824029705591482802791355786002765057932088921943155869984342689,1034939117892732805100198350627025570536939558770265792830908196513545966388302759802288849570,1034939117892732805100198350627025570536915613527439763322813259324386406298923945244626109092,1034939117892732805100198350627025570585985402388680743682710033094905305123341061324900778661,126335341539640234997582806473025582346922046190024504843350618124442219990139748464312998,135618023157807479225346459371362460545776400871829104535228292145151094991915314631573233025815790247,69453588510943373134441959937990623030335616445752234541258302975240155029104935117162982399669289642,1137860329527738853598058667883250708171920529026468647041005057471361772013844339357882503623074384036523,656327848222774820299214395970361204477976465688108672671327874676217589618002529983281691123865689385609434379698860,126335341539640234997582806473025582346922047171404300214966200506898477250927091668599469,568963797081648106748376821639195637659086553776562414078579778709173804856302500217038582037086812095150,1128900803646213896074119085199366573624811014182570523568599883465703548748616665975893816090063636906671,1034939117892732805100198350627025771502280795725132001581023899931142871031422227186377147056,4660951425692861290482702922868290663703237058412033201264224445296775631390163009626242491244287118979220145,15537586417949219714718825263692128276746097874510952883998062144634034187690540979769063051300249503711225651542508940976352146726437554,9247955383469784305901889582725177198519599927274649671313176009145347524035318030619522217144628588048401075,8478221253777267139380824888336593473838069346197880282544035150269121391529411908339294007313076,1034939117892732805100198350627025570585985407505140752699198089491054079989849676294324863669,8478221253777267139380824888336595120146733360341764010946867714004268530289708184868924164260534,8478221253777267139380824888336593473838608907361885850135122622731386464057841321817051391705783,1110983392621605205557985542559934170860723535239153569465640917971469390924339062682650588913785563628217,8478221253777267139380824888336593473838608907360057768782871429935998220354085145408574905762490,8478221253777267139380824888336595120146733360341764010946863061462844840566617098537071403975564,126335341539640234997582806473025582340926965269414780751600024676205175700313519354397581,57121216564491332570771787524747498066439261713217413870751883410084693289466108803742953525656178582777512444828,126335341539640238641947522039179600286124046669709303626200716035792172271678774629745635,69453588510943372405807717486688990904294075358619629605770888716952885410161879489351373892429661156,8478221253777267139380824888511839709996835412836365055985249357518022491441820753646710056666085,69453588510943372405807717486688990904294075358616636450417635027776404263624476541727114143461393382,8478221253777267139380824888511839709996835370924882602246946372353261347739901966387876301226983,650183008734259111103891647818793130581606677358987193250120088585758791714973569762478004112330610642697227805508584,69453588510943372405807717486688990904294075358619629605770888716952885410161879489351369493040972777,69453588510943372405807717486688990904294075358619629605770888716952885410161879489351373892429661162,568963797081648106748376821639195637659086555383843833131388713305435596854435409664985153286188797379563,38180582239066195697081630664263637411989034005258435832668547510671085191176619796281391702704072120789298738350612512097260,38182514079275919691634302344926276000919618809488062773839052176619981617242917210819668225738236163736167629808,4660951425692861290482702922868290663703237058412033201315108451900537800537992948252895532883378683477345265,1022705463600288498774858548875139748028708053860824671893280547879186253529555316769305052146,16588309264942545691135776654098544216211887774358898564274394010293251121044379606405806169375734,81325058286179602478732507461016077310042975959863424642338960533493243487200031517054633407416639326183584023551]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 43022030119827295729576551537309923542936608404507571485234854715549359557566076171263463547189505139344380802763167898358049467514694095608425028188930803403609742185297282828817768947910262503192900242268274678957342127470843181152016884290568967238247703268888319905224230780083428471914631049769191744289127605225579782284187966902072992440983363325017293610382343268896864026279968156996576903908101213183633300207742770285311592732265351839109304471192432382037667530634928743407070447196673428260575221703893930097942320392245026584487789832240406864024689931517450594108158055048707794031422480723456049729877479790753547030743411315652086436763892988928771259656015143276661273723560536985758932663407593816918263511556341349347072601406454883607979962577525901640898421690808563540403140522233312961132489962418173492836234794358115595805624857876590514278018669026105959585125913364411799255209002692267162027763048796721412155628987884562273243185110147558605818314764047442538673705736989651864750294377730137913388633972880707677607600211965445049974842476878098380660902973173249393415619656372763680983674438938006089436044793300125531037103093557792901799160542269527911196270828490318429010647892581048984822147820896216627415699768416075041973210224284175557044428974221019912639174513818569068135865789617172441723679263721446887278118468236582972219757092968012260519575398300717962317988174800045902436284421273044509147843718358680656955692451614415132347156716258665976526754501561752497034856133429917477509061517338434266148821083330335568180257426778396475027464169410565395741922348829938063919731808043259535300056535232444758519634565927453780515379178585921024416292613138749976237001012081279679075280377247279986101815929121130018444930330048098802430865090328666657980452767777008058866697783770829526197612063513426191759570069678030109553361573446164619562836803417823949712143571530466742814183519156254242774986075147550992715767809139985144656346580538599672689662107279327525233878296131045219306615098136587715697547336573139248819055669847031572307909706168859710344611213075793649246520317033241211889722464868920289546381570900559427421526250157152777905243449164817210831653877134254880591263553652068231674632138440690600724150937744971428594227399136473040911820895996005646569799515345026654564097434168381448333295743953171519330333816995929583789225292394434457615905946565369324608168960449034629483736208439662718031510424529438835768212577724852862721782512732899340606883470251073394577133240084033344255142529049171947126773625233002786564752234722942777011617874622348158644248949419973539672774404482683467788739071352794917677662494553391926011284852391456052310231821820256129960787903405404790551219817341812334542993402972768438084967970617116406297117158491522864760216942658660322462292227138653929952838387130606033716811519678000198073010387641985742483638361648838075508892803707397897647887754974171697529808287891455487885176059737374153922696688172082587490952141846520626146853626301320427413727132997267446730468294686995453894791334326993591828386493866805359409834700126160901363516155882705011048035951552220699686270012053)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [30411136949495959764701164977841268370652848332978020897039410086722335142827847580597166788060233823608953850889333219902497,1034939117892732805100198350627025570536939563886725801853377860069892551005438122106743276583,8478221253777267139380824888336595120146733360341764010946861732234849055650744194730011123631144,1034939117892732805100198350627025570585985407505140752699198657398522982236621546817360872492,1034939119228436288462283984711419547181880383430126566386029303255635518308063808911793308829,1731606915225956565090126943226637687900472807097479583587500378405002877914297517851967341733,8478221260739914251321290069935893879896156449933476830514547734009041554007391715416050386453683,1034939117892732805100198350627025570585985407505140752699198657398522982236621546817360872632,406371371414397342796319235335075154402001868917936110294786412229046827980175247527576205916911238625112181342061753,15421794621538114987717269622471371666551206529673118704803371224630270289611784832311,1034939117892732805101744382283185869208938488637590762930945057712926792143786329321058190653,126335341539640235770821041774305064713265607962434043645962302973823439336385279732860299,8478221253777267139380824888511839709996835370925247754610704189081162769795151304852461827769742,8478221264222026838673243760411842114965106360902488816264202963244168288508854443727959902766536,8478221260739914251295958562483107080530215407561824096708597008264589525279678616911678382654924,8478221260739914251295958562483084042662894848690431080925592692082069655822582450250285209208283,103942740154348961470217180025447342791977167353143285017263591809111988214448533387604171594864911017784079482774808765425749968771654514735389872342527]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 148377469926911145126754230158710237869293123689171053643548660770315161590466330748499514092004987162968981940112280246977934718318952672584996781474723045499265204562673379448295640656538127356425358092530544782915164191343558598414162439590855819779218859390789221998456028552880781190542599691198939315653632096766165879299869964997230175129258911531090475007954803191452943641257320947698718961009800523927323530127166297550208583219202869302486384006618182198263807086756192809558858710109285642174615289461121987948966206886334329512401391867571521180355612001704026109902764127616410715308547195837837850989642679767643100925350255043556500500726903764056779681600520872373023537552433576843147841198093521547822037702854530824723457592765297444029937591246855304919738868368290871093594186299879291646689342860823680114062413638230450273473371283153851816942957652386394594677644441829739861386704261384476049531056823750935992908369936649822342238904879068445383895106586063817915062860598109331816335049999004478470476023899165947107576457813097493206872776888735417322729938064922218329114543870106648202906968649185423738879558282935965046234930886109802034232130677178302984857338627968917264353153342708041033946011761995975686143372454974167221257707315665547688037221380440476858841350588164129815587832027049837103269559734449796915859997827687019236543906625388237148859668354825252897324076229183347941779645645813913902295346843424864743571851074339840437370384668386086345213798239311155975271062660382047143021340699305160135077802770292929000542005524265327722947867276752989734511874683348282312334078144742445316588957423644723999280536679470319427939074397005485299075055566634767617826586384284258501658133665620313878109758503380856421609151406909421608500524083538773951569620553744797776499913270485294243091475980314001732814878380171570096634938515123952885290065628558932790092320214946622185679776832532704545648177335000664186170134281406461895009469560290683644855588912686960044600875692561382566480003540255387962851102892092881516117106232570122952997941093294413256909178518933920471294512786520204557687428808485822096383757827897043913525492357252349357294120331488286929531652735442707608686138700673897353669102013207695481238593156902837450425133521157405649948698604672687082570131780522425610383624500643583540610474188023658371723355405687955655873748360510813112248100365795428645166913735474021396410748586763226715395426131480554751312993238343141657469953394703916664209287308450136496016984442806405599928543441511575891954565901866478870766508304552918698291160309261199608195945164502720315865941610412948721887171086822069340532909688264323257679477706273276021534089937671166853468144384966296140877910566134653124885255814144606233914300781452278632114614228163572839401061476776828533092692895501599929878599867630126317488307320540143038515028012360580661160069722283157)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1882543288761976882779342032567047809674247581801038614426289709065261170334746472]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 361 s27 17920 (Replay.Compact.unpack 361 17920 1651037160502592319004676301533978287748117366562049811990142714045476749418204236665323789954007746880469706170580335683936558604889701737619857347812515443570133217627794641389008354712742726536687461887735553993335960199361003038809401258408573154194431297463658830083616358652464044071487429644788637225502317689231834357698081699493531919719496316392449245912906399863458248466935737723221761321553601738075809087048216869172980539746130995276026819496044486126452575750611337057790376051952106680633812901452052394076655443964763078189761882656997074331237862075729072203203733400045376840833044602410153618551386458522075857683113508251223748030357585530023904121510380279394662268079673531642750106479604938998389634248227460448572946238110285326046931767049008680551723286335264923332365972474081001726172879506500292891964618753582510927879323285137354518342574762429611482571203253297740531050235147423215304984090771664661431798745957901990133550215277560103729357700190330740192712690578399860132990713728331091924877443922940980731205423654586908871667811622516167101193265369980142066129347855967278121854171913259662799472181862850063277091505532318898260597993416711023010108908454490472883870324823241586931274267263765200579448632495793984156673212558744454002542715155380327224208867931619444037131859129491972278233298067314406912062181156672509602730041690439309848334821245922435951413107830956808219603453445490857827090659349055118343876813635820296057030711747854199594463684351970260576754344972311332967031213231574468359574740564546576133717573152373582461801443067705445927076277856493219808721662766167594081181033797590398193653641259695452790242302329843542988360572481413744041016557354551108931746494096975868445516236041960843704311687187960336824214161971977897502989007969307632803722864650371824702185819815438627151315294648326277680164946243674864840752635940493412999796587219690244514552921134213568842711099332713817466446845451028494055283625994373061517073174048558662273680945833049414392505454809720377834466452967919160128692139839439225043538472182716921515735891575779963475438272946540642796658455216668)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385749453036418888525644347315182339489138487276842909704 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 18280
  rw [show get s28 18280 = 32566525367594646634385749453036418888525644347315182339489138487276842909704 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385749453036418888525644347315182339489138487276842909704)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385749453036418888525644347315182339489138487276842909704 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385749453036418888525644347315182339489138487276842909704 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b16,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b16 b20 b22 b32 b36 b49 b61 b63 b65 b76 b77 b86 b112 b113 b125 b127
