import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4342021) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4374791))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673446877058986333161201668) (.fork (leaf 653673446877058986333161201670) (leaf 653673446877058981934644903940)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 4342025) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260111) (leaf 4374799)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 4374807) (leaf 31338296188937)))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 18144022454287)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101822022495500225963294736) (.fork (leaf 70925010083873) (leaf 4227361)))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4227365)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 34638307647527)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95110776053797))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258007) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 100613300412471) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 767558489956262898957153517590)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 31339772813337) (leaf 66524279136309)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924949019))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300270) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (leaf 4358463)) (.fork (leaf 35738356162593) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4243781) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 40136939708425) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 51132727140365) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330887)) (.fork (leaf 61029271330831) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 4342095) (leaf 44535523156041)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4342099) (.fork (leaf 117105840791635) (leaf 64327135043605)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4243797) (leaf 4342101))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 53332690018391) (leaf 66526426882133)))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 53332690034775) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4342111) (.fork (leaf 4391263) (leaf 53332690051105)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124802288099427)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950115555052973120356392)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169038) (leaf 4260207)))) (.fork (.fork (leaf 4309359) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 66528440377399) (leaf 69827109511223)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 66528440393833) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 91818415939715))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4505991) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 96216999387271)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 88520417992845) (leaf 88520417992841))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 114909770817677) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4522391)) (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 88521357615247)) (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)) (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 4424097) (leaf 4538785)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 100617059360903) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4440491)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105871919))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 140203773124783) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 133602810945587) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642742935) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 106115288719529)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (.fork (leaf 4571577) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389089) (leaf 141300197744801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 119311307448517) (leaf 4587973))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 119310502125765)) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107668971721)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)) (.fork (leaf 119311441764563) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 1168690358751333830316596068440)) (.fork (leaf 4473305) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 4563499) (leaf 127008962797667)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 128108608430249)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 4473321) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 140203773255855))) (.fork (leaf 141304358904047) (.fork (leaf 132507192074449) (leaf 141303419347177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 134706483716275) (leaf 138005018599603)) (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358756543) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304359002353)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969585)) (.fork (leaf 141304358904001) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 99517815234611)))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 16107044875)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 131951596797976) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12885426211)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886237248) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 16107462768)))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) :=
  ⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 131953475846196))))) :=
  ⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 131953610063926)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263120072776) (.fork (leaf 131954818023496) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2695179) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 18858770448) (leaf 20335165456)))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 23019520016) (.fork (leaf 23690608656) (leaf 24764350480))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 26106527760) (.fork (leaf 28522446864) (leaf 28790882320)))) (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30669930512)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 42 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 1 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354285072) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3121299) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 20201013272) (leaf 20335231000))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20737884184) (leaf 20872101912)) (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22348496920)))) (.fork (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25301286936))) (.fork (leaf 25569722392) (.fork (leaf 26106593304) (leaf 26911899672))))) :=
  ⟨⟨⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 1 1 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 31609520152) (.fork (leaf 33354350616) (leaf 34293874712))))) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2695203)))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3121187)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 42 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446)))) (.fork (.fork (leaf 25569902638) (leaf 26106773550)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 1 1 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (leaf 31072878644)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 21543436342)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 28522758198)))) (.fork (.fork (leaf 30133370934) (leaf 33354596406)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720))))) :=
  ⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26106921024))) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28925493312))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 33354678336)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 2891971)))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3121219) (.fork (leaf 3285059) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 4071491) (leaf 4071619))))) :=
  ⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322358344) (leaf 21543583816)) (.fork (leaf 22080454728) (.fork (leaf 23691067464) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 33354743880))))) :=
  ⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 35 0 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830))))) (.fork (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 21543698518) (.fork (leaf 23691182166) (leaf 26912407638)))) (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 28523233392))) (.fork (leaf 28925886576) (.fork (leaf 30133846128) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩,⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4342021) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4374791))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673446877058986333161201668) (.fork (leaf 653673446877058986333161201670) (leaf 653673446877058981934644903940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 4342025) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4374799)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 4374807) (leaf 31338296188937)))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 18144022454287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101822022495500225963294736) (.fork (leaf 70925010083873) (leaf 4227361)))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4227365)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 34638307647527)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95110776053797))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258007) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 100613300412471) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 767558489956262898957153517590)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 31339772813337) (leaf 66524279136309)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 787387293610801321311109300270) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (leaf 4358463)) (.fork (leaf 35738356162593) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4243781) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 40136939708425) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 51132727140365) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330887)) (.fork (leaf 61029271330831) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 4342095) (leaf 44535523156041)))))) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4342099) (.fork (leaf 117105840791635) (leaf 64327135043605)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4243797) (leaf 4342101))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 53332690018391) (leaf 66526426882133)))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 53332690034775) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4342111) (.fork (leaf 4391263) (leaf 53332690051105)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124802288099427)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 891386950115555052973120356392)))))) (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169038) (leaf 4260207)))) (.fork (.fork (leaf 4309359) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 66528440377399) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 66528440393833) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 91818415939715))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4505991) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 88520417992845) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 114909770817677) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4522391)) (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 88521357615247)) (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)) (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 4424097) (leaf 4538785)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 100617059360903) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))))) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4440491)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105871919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 140203773124783) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 133602945179827)) (.fork (leaf 133602810945587) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015642742935) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 106115288719529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (.fork (leaf 4571577) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551768223) (leaf 141304358510783)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389089) (leaf 141300197744801)))))) (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 119311307448517) (leaf 4587973))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 119310502125765)) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107668971721)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)))))) (.fork (.fork (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 1148880900271092483464258715728) (leaf 4506065)) (.fork (leaf 119311441764563) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 1168690358751333830316596068440)) (.fork (leaf 4473305) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 4563499) (leaf 127008962797667)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 4473321) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 140203773255855))) (.fork (leaf 141304358904047) (.fork (leaf 132507192074449) (leaf 141303419347177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 134706483716275) (leaf 138005018599603)) (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358756543) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304359002353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969585)) (.fork (leaf 141304358904001) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 99517815234611)))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 131951596797976) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12885426211)))))) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 16107462768)))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 131953610063926)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263120072776) (.fork (leaf 131954818023496) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2695179) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 2891915) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 18858770448) (leaf 20335165456)))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 23019520016) (.fork (leaf 23690608656) (leaf 24764350480))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 26106527760) (.fork (leaf 28522446864) (leaf 28790882320)))) (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 30669930512)))))) (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3121299) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 20201013272) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 20737884184) (leaf 20872101912)) (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22348496920)))) (.fork (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25301286936))) (.fork (leaf 25569722392) (.fork (leaf 26106593304) (leaf 26911899672))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 31609520152) (.fork (leaf 33354350616) (leaf 34293874712))))) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2695203)))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3121187)))))) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446)))) (.fork (.fork (leaf 25569902638) (leaf 26106773550)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 30133305390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (leaf 31072878644)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 21543436342)))))) (.fork (.fork (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 28522758198)))) (.fork (.fork (leaf 30133370934) (leaf 33354596406)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26106921024))) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28925493312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 33354678336)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 2891971)))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3121219) (.fork (leaf 3285059) (leaf 3285187)))))) (.fork (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (leaf 18322358344) (leaf 21543583816)) (.fork (leaf 22080454728) (.fork (leaf 23691067464) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 33354743880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830))))) (.fork (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724)))))) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 21543698518) (.fork (leaf 23691182166) (leaf 26912407638)))) (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 28523233392))) (.fork (leaf 28925886576) (.fork (leaf 30133846128) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421459800942293979139,281815159094112616011870430550123876357,43893531317140859200334999466348551,29856974738307892275596510602104841,329669314667782341886561420658827857930,29856945013238511299420266272559115,249914984625692740376979467474434691084,26611551472501694385986224773140494,297767842154853557047076814216054706192,186104251986542214890497141950568992792,43974660955555465882030788471492633,204715715923834479875035254791665913884,252573765106094788093570493781053444126,26611551468874179003327384360587295,180786690887054981592196098807461842976,22717804197570936019325552790081570,95303864356,2795589178279578608743152335584827031729545696354209435686,144159117351,43567507215594198805125342282715176,252573765135816230549585931142220648489,42512821916204311943080085215842346,180786690887057399296261342489443831852,252573765106100831984798803976665862192,65041907921175605201674990179909239969990794612792,3763488851832612090560235606074,19180040270022906191279623248289334568771031101,28559851305147899529856113934078014,32886730854116157514563312765433374896712696565826,29856974738307891843248747082846278,2177945403340812686520137377560824216293457,22068687851214777970012097658523734,204715716399240931661029344854877540442,13738239170499473369203402596375472641592135771,43567269502090665129625028923592797,252573765581478272060221599536183152737,233962301535226727747133575536386150499,180786691055414826934773596026428461156,180786691055414826935007800800579948646,180786691055417244786286724495748370536,3169205089899514502266808701033,281811994949073091083036218040371122282,281811264752620426047860531181550571627,34400878286054996355003299541553261,139864739950,140940972146,145237708915,3644650234838908657026756776052,281815159004971260743622292214492958838,3644650234838908665822849798263,24989711405599679413259709092335738,42269670743487100654289191162679422,29856974738307892383682901658996863,139865002116,149533528197,29856826167367962444069992996016263,3347527697054309484932488564873,146311647371,281811264772426257750606996552715341965,139864215694,233962301564946960096503588171319087247,142013272208,3644632100508856551023087980691,285803329829589708031888176537700602005,1287211731688800043706501192404475069912759643485245591,15578396065443909484708332898619545,3288099320137791868688260272283,3288099321908733349556975440028,1484759985806680735895459857299617038740705919328587934,3723878398533872701730916634785,2991094064391856910206391095459,3268289863133344097525284802724,28337441763843861024934,303083537579696611855188474320744878257,1393966071032206892330924618769496099524787,212692057929625910616795628322530791605,329668097554835392535778668967513034934,233962301564951795799709967101868380344,212692057483891333409445156183183167684,10794834846150292915282529805323486053961765070,212692057483959033993285395959386706127,3169281252668872079474821173466,40242826357218858161672763693600987,220668398984603230484223859161219600605,25962752021863400093065534578921696,25962752094399687139706233443356897,249914984595977343288003923809345999075,212692057335377215059369014069516308709,3624840776063483376198047174890,225985960004859882678661500509356691691,265862476112590165051119559366939251016,25962722379003041012121119165550927,281815159004983351034998308820271501648,34401264525765547754731697400451410,26936109646286007343011323707789652,220668399459944399538034935507264639319,43162096766047774152942870219264344,186104251986539797038821883895201075545,285804709201814690946484862032551547227,244597423605431251298635693903765213532,2341300877964058310528334680080217579884893,43242750948432238402841872903016799,180786690857339584946068513693184037216,1807715528375983369304425462182405211591011,285803329997958015855437189731939979621,244588337056227926256283004403328782695,297767842768886324823232586211785707880,30830530399284353119650688324735337,367306195194520756163875616399079796969506016411164227596967835421217414386026,370924697983246128046298207659398678069446844143390550711292411199788774855019,349213681251209846683630516436599583941601243199437695883336563181926147690860,384494083629473620198365360392425160761463934859348672610973418895446249836909,265862476172014914599720371986606068079,29856945013239396743135804331037040,29856945013238511299349896722157938,25962722349988821341376621411570037,138792767862,244597423605431250413191978365706735992,32454242362093741088905258800255355,2341300877963929563555027474510490168103292,22717804197572706780649241734025597,29856974723800044570451421764784511,25962752089568706389893164498194817,1039008714361270012598255145622340336409174127858468168533508480677773983284307931367914869123,4912455596463784758257670164869,2341300878207387803441047987334787848638857,25962682735907564155164629111148939,29856945013238511299404873109770636,297767761025218769955777781656116531599,297767761025218770251015761027040022930,180786691213871151963536491380830638483,34401264526974473574346300805321108,2341300881777161219535163002771723456516501,36348603640774365979220955191316887,34887794776707811614253449079099801,25962752089563983807211123655053723,11419293828649534393600535803458410905525064096,281815158995077412869076037362729095585,41657524977320113908159717963498964063937754141093,19554550582484335173139072342036903,285803329997958016003047179914728378792,827662427258572401453511522205702636179882,42594189297145527381072347183255980,281815565128544398711162796566763540910,8511526793482488221569203617298320892566853955308892452525319281727926098252652534642753663668667,35374632025900666463176820036080061,1372119534895306796652835145587593753399743,249914984625687903935524994637622907329,4912455596463820795857493037506,244587769029903480873579303445681705413,329669314529129430118844100839923421639,8965841583733046445585377934158041169611461070,10348640242513888695765120031128780664122118607,212692057454238801643915383324452229585,503904675466686951507307379221643585839329113338691886904799429317497594319314,16415090794923741379123705045641839308094575063,22068687921332918247504166001185240,44542568424457712653901311507501530,18905176734922843553400444206977505,19310735824332138836455026089267683,40242836263157024156124961383420389,40242836246231324181125711494943207,212692057454248473050364196373801210345,127330230949820145706645025496789705666420842631327490498587186381252184673851629466554879]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 421467204736085401762684871772146583870622154353037449879821378072399461405673379262681828601052535309772966050887304874086783091377110186007069042329178267230330910774097785566202921707387947385954737192378710966998272937871407984149797107998890966702960378471339276446109597694659646750327836457557162169661499238043668113549622232478823127575972100955180149591745650957915439036884158684822426586707940732374381487726519831186068397788203734240564718955756539119580254680740762907352707383312662125555698895166141006743331214126278425228892231929852954044730820691206212169049170163290549717897272056938684358007950841407374727203958952280494615400395184585534986287793286076653786293248538843632435195785530711498435889850497423009831853530435604647351947190929391488917996604333554478810489569930078578134732241928022262974497497386604646058984546458663109412579217084514554644832047615782645756592437027217956561379552577140748802793718656991782533052907606441198817474798484870487739331362507339957371850961810783960866393754413403281426544647522956282809492426317915122825071996395160377814185171350506036940567315559976734098287218495419846925645632884803316241640697159107586913472921391971058063941948393866801951210923225889189641850542734203166490627615269891301976237155295309768286530159059846246099230622116269000473828380624564713897326411333446291809810444863552858988886638835660066923080224943784104428100608601953170245214381919964197245693222789035817477062799203059448047016088593089470920414919760042320473121893025649284818012155811042168097357683251848400764267382873306406162537387119774625500671472493054318217599496475308559970759801811934613136695678107256009615248148142813912128824891278534364940798138180613460345054464089577948667024777635563997226272465373766643700985225744099482579463849666090018568107399588492017787556256133702778730922377165497860646258829444842356259790243224203752229490575164822357786607978395212810657738461634730903307722870964467699210314906207866527895353896958980545418778254374016628186949669774513374847728601804010326707792655487392955649601679631044682033235897495860340181771851678922056278055233164887742979984296233510620661884714728039418251090928175072888046585477418964357840297423779365553824605978670262059504528971302641605972359059856992150996220875282482715962702458555681062008127807597034961214377907998057799660005990704898566431392050710499401340787776558995329384459042570184124443694306099663557901529269253730288664579791838309013462564125531389486238088042123362821143561975690764287936782863408724845383173671335607575056467159498850604444682190039653589192338720454242759148843798343650700054709806186971177924660089744186499533012656593985198564888452180268068953441529966196996715737934977954831110796541056273837870745584145097939550940795784949335464261636879950507049924725114222837578136844009055255935539200923129418164541883974543222458322397498263873305583416687062013209937606564993043679343157629740629983788889220238733187791958561386064603978950762663732534552507600124933797557425217664712195210847465283887291589369449262205547226770067488362454413777049814217558889090740493891157099089962215744741456403711670540435595482367345932814262397595785091469003622113892044250248251292707494954645108927135993704697278245371983600252222023152679563242325274005570827059857530074189945652482565998079732354694865875820894054612951085827301026006957173669686268762381294464630094911857972152638686267704782)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [51226643199527208370981337396686847579677042158834953973666370,10750053648775712142116405828025769985263276615,41945152189828673927506035142103626,308311653630080067805385291,69726661132089371848223783141919720898744213584582491154182929526399590056944025168654845348443591244,66871550712212615023107106616113131618596494774871,996467079758656230223302957909122080313945,220668399459952862018772237913366631003,38133366589275718217158620500136541,220668399459952862018772237907192353375,10544766670265815057580245487241964792448763014180277588577,44837182030581146992660597704965795528504152393940945751582987722316583522,220668399459952862018772224714126824036,8965819794361908428420703800144429048618816104,30830976061325863755319075577107051,30830976061325863755319076650914414,14273522395462860522738173093103603825974710895,88066045144413627444381677936746929051462504551026,1219673034758115266966141535108831810163316,88065465521041110617302666452590297937527754723957,1137509385371621685994188157317080332076561649256305271,4912454387537965143628763894396,34400779250852148744550678072136318,200727545010060170946699873308924908159,209169109764028522096759424,496667669889354689293334192658600591598499739297089351652333330317003023716997,170155869668251019964563625116552663689,2090047238453343416119308416203688190935338709654411209475467701305746176778769042,11419370061872423850585294114507215257245323928,737246709868750562452020250820216974100185243356877592690220798639,30830530399284353119650679734309570,15482302911261649485147557165980928653380416053777120674662878138696353252122670928581,170155463990343548956717679044817851079,170155463990343547774540764865192792776,187428449716935442372303115347059610314,3941850149484205748954369037004,8475285085044612686944194650522234949376676563,42391175810920682455504673209718139256945842868704411309668428057110427827557163956943122873377370843956598280963,217629081023492809168786181,3704068939758483449699226030880,249905249039370008780885810517409272612,29856974723799453788243500499112746,15725366300434135848083839344751163913357478746409784534227723568932731528163791278942,232516966545959074385116550562885827927806365580035827408705814359956720718702,9412674846743633762219446218484860547871061508843180958893027390566792012940508799194376505463677,464077284138100663542749727116677618898266335737483684641027691397,3451269786599900310787553914531660337871944019834151177021678286541748,3195122314862895941869729151088319514602460603660533873560658662396857,170155869668251019964419316406108820444,464077284138100663542749727116677050990797433490711814117991683048,24502874109260193320881697697502201,233962301564917944991317048545599984635,1171457320912802510308589840676256180382051354629107345913064661056320385105604570731248008224392245482495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16552306302530070895933591879640091700076666693800270026309896891808200520377804013350024827056022901998934615157957793818533366751897723045053364242754349336963308711185126721514696527602885140154738199474880716645358192081237008083578042540851440967642737937248338032714358358875711390976505432111867583541962537802590113161915996024474189848023586181674391890460581443893546666070580362308357566659681192162601056516581791167808912191054868498887207354006804761977094596681466109843336904113102924333508358098395664584549619706577346315574743101116879144054825082029387749224782369384756372857386004568805566610353830062015296290684054086570151566660494828810644388496318410489120790425454614694586757705792999171075478356464395683612472025604138440265192725647412623188671447814427763614580239412059779610569558339036256250874528949348463971886392780365378554416510299334034242663947046977966734668507316012849394862290014613083727228702006592447304665409262439499802166321701790897687318212440374966778182512066802540900707906107098230284394000088138488306803130429274662606725256446891251055991665046580008837824473785675307174353893605879119818705817742949222870692387205023959679677773849805276929494992126332280552440366783485646623407593080727401039548743909583004259294005331807708777477410626508620863673602718205446952041900518566062541158906885645137838467327598581938137543499698734893691816347343592729288610399337329850890681545291244663097293344200599750604532321025031972067016824646165360861799934498640312603338376470946230796943203014305116169739387248878200238702986460648592992320819299999298940519461068319936642766193780341815007825234408735932432900250370072669020191111492326211741380579086790480264671591494476003506562532851756998116564590446693826236163432039642791986207431648237865320710161331070251858712334238916982228625681043248701454015367078399525002772905398773564559916123850306566274582193415796150666340856026658614200023693855606473465432277933739203110448094515378772277497750138974498425250313470350351377928209429537187056687805161679892986701008795271495886039741704986664948126274094007955759617190587796088248861898484182161121015583289797218527126056412176135759792285091102695980179493838780386192290919854428961798949939973299229003484797653477792671393498185400734488879755331585110889616433062921432124781209125406892035866885738243474788974206070903963288197182076920554408046319395469214363674072769019669340888950509469879494121937416914609746211481282709909612720943938472200940987732230212296356729947407546641263048146092813270427314564500408363153691619232738907298727729994076085473188137203780630212923017911682825070333000390067433888484727456626250044660248501526449701196982675726893592226407535631375554101610866719724072020189429344641831798647901594713786946502650320543063139496767332034952852890447875619238634856014550203305636555307604570305987134540409550759908199564503153722787936392361022469721392062119938753101)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8511526793482488221569203617284837628224163992999474635103334048268182730139204912150466366542861,7806202833410427667229274312619432106156364818,265862475864968302991017218532130722836,24502874146735860711267074377716761,1039002745875082239745770731776409861040177273584116123120264409700397697382664486099690394661,6277865060527065260115665083297446362814382005755988153384,220668398984582678007402633110841857156,766312084266566547866958003864331987991156056901751951,220668398984575424452448907742681633937,297767842768886324675532517439380133011,29856945022911245589494672979956884,54640601848978628977417979069068260955063583262370134439269531,1919600378470963848643046794977651218563084659028946662286237006849449398354121925,40242836263157024156072184019195084,486716787220562323469869192668086585922716828809031114750749995207701904495821,26936099741556029352577140663915728,1481023850745584433986752530820522935096530,29775706427637671673137684370494684,252567355894381476621533790031094125803,14151953116716550895401356738231103090280713086409897068997765110089863691813436818784172081681646,265862475865002157194043504385235358960,94273635818458638400317877930098359545097437156594,249914984625692740376979467476850611444,8043308870548292117844495009600120605035829198738579101004,2842205156779572126445243956109764545549784,227082254202743663973572721739270316897355778595754791242155169992229337503205,72022785817553596442038684583002288064722767737961812112292030995252102974625187985892333012385852516354235530481563940291345722538558999800907972056575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1912654061555621920203802562164745541103273597041564146693711857645149861227205571920391461119708975128663571286406292098670028519509891660182170978557281436246385442642507055519807043240040774414852625533172908699060919706234350620987037680428431490508458146762690221026291566785148295982518901841282208872000006625647860164217108352581764244566415642929967481709225335844666282029478403879589200103682393359590030546298838439909126365758837988569994533573876934521544850916355208071895773678204956586721577010132225214889145868888011829916435941976421529493865303532066246827999896940931265614050257264178254601498649293860699663655363185360118985457233625867290101131577199320029651663896927861375583847490095722867150884872758792924715265827786440185710212440071695553021712056223332914552842420081509979169561084902653247357556963912876875317123364861937627106159857502638931777342201726023030925530897733631510222641108572387749146980943175825677216747664832181576857824994866481200463706138212193938847338815958460059771102945864358787958999189927268920655788134167010351474193147452947069609867511573996209315799886053508708994346997030201094314435084776184443889886788485273210805065303920419584723192420720225148026722253194758419966811947052696620434987985077907425220729576882714597888463536369972623052115368202359394758609778413503822070946730245255815756155946287296165340909140884369991332831204199239311034040331612791235400855543209380655267495551740232746026137189020713316710805786935091343865481860528258958472641243406377778398392531885380410461889524030076238651637204718426072860756634208415626075133706550901041528587292125101380426528161744325514890717797796882904557808297271689008602039349943639525834339743862884372028532890561590568870547216577817914903458535250521385414801648156767008590261937677363012780469392894017257368374278483595806266274035786395861675556590770999075317876403776497396043734137913423866031317384909580923445814164374564671726554568607139671744450372561445324016738146687656013425305698821542407782066924948846891751064689939531405226841665164879137610141553982020880240168889418378321795725004262256520556415966916287590478554185501808587339033563807630121195118454552677226051704411505421254034501028899488731341547188315533374906345531000722354354470603929686214284212878622284566617976283821652157232929455361889279281034442173546753284562198745704990190741776359114093505145070505938123620717658256473451171449279990935903347107844225048258645401721487558598663292589326286772741441535447325550187340288194073718310998396163293221927291052422207154040818883260785942718000811813008978452949858637322707113485203602656606429743590996723831485611315144803804596600166670113193142474450010417358112874187031732737265851907033929374109058072552532379404333520119429484343020910021323365239212165342853245766458696688652462998711175681)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752089563983933327306921514552,1038999760842912521911829137885499120353645460399473878607805465810468334657810780736799053426,180786690887057403723516010550748518089,289791419692923541869961864077247125195,30506011845625926320801136804271820,1039013189845394366580570085423494704552160324883438234749726792555854927361375208913682667219,46605911636671548587550362826777659050871959972667253005752030,281815158995077412869076046160164296415,571203542291081248575298771406608842390490102924312479905560184464649357084385603053214781655091073095578,34401264537855543892709526683785117,42837340469862738669863241236420516,43486615319706200879726026239842214,504809301163853484284054027542023960119432785093892203811357691692559415646121,497572295586521222070080840978980965878603411052289668558891592692064845043626,495763044192227651237335675871890328723753546361034283816332618958320117749675,45110475893359959425771834543511469,45434994447018386152554990564087726,138791065519,138791327664,138791196593,138789754802,138790016947,138790541236,138791589813,138791851958,138791983031,138792114104,138792245177,138792638394,138793424827,41944676733798531495709248820713404,41944914447302065171209562179835837,139867363262,139863955391,139865528256,139865790401,139866052546,139866576835,42269195287456958222492404841289668,42269433000960491897992718200412101,145238497222,145237448647,145240332232,145236400073,145236662218,145238759371,489430664312022427079361006095557597357670365255486816399867231316508453115852,489430664312061921800109137629227708763027844074632065470424782332887368472525,146310076366,493049167100688558186347599377079094478085052276288084026100280816755738417103,44218049870799285927118155486926800,44217970584600067152969673089554385,140937697234,140937828307,140939401172,140939728853,140940449750,42593713841115384949275560861865943,142011307992,142013143001,142013208538,142014388187,142014453724,42918232394773811676058716882442205,143087671262,143085311967,143086884832,143085049825,143084656610,143084787683,143085180900,143085574117,143086753766,143086950375,143087015912,143087081449,143087212522,143087278059,143087605740,43242988661935772078342186262140909,144159053806,144159971311,144158791664,144158463985,144158726130,144158988275,144160364532,147385391093,147384997878,147386046455,147386570744,147387488249,147383818234,147385522171,147387095036,148457953277,148461099006,148458739711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 11402427990827361130391620177244808846797639625023665784497394832146849308654418810800565984098934980651610538745991052164739691205083505932560047714811525518254997888143695148740657497258288079796273977104858022168914104217042370549873633343179349436161383330518181319771517958059600570486400827557752988966823689178938814663023042852036465131006349008807998361966391755641771403458425003604392493633489604897398663592276527912123792960126773892133312453370021475546159502875131319461378408768141149866817186160513849827840978821052941803094291107059580159320904503707320596387677300810733920303489064766741870417781998679878823409921825824544731599599345986617414511071597504161834928701606071866848562959489774953495403692674476795239703681435421578327217591475369298220839473712319347099163770726441612252954714165792107758675389451641289218146055478126703194801039478305987175060784628946232108962458469865473129771074198491907269805304586126581586075458637871468203957852508315903616366448786815777686216897021502242861528273632908359017892722036988261414729650885527194446508943125176279474247589781874768584792758200639504589028118251097057779770898100250821704848612134100641964198997664225693416896922089391594696675978375316426617722520293078072142869103259890268538466399770024727258662921872589787165676230180646653502065510357250379928484377628965656819126821459782422203944441852366308108297732391975097790083359791975837541539374181733502810194481193204759174483490173635621719230516687855440252500521195688121187057696678047440046864438877372409834437847896233728275227721257453050370794724256293690780889400969964239559243269144208527190274937120554222333868010649188744593355595634445559993905637614822869613270982166796549147751291309100718136094749329977639319114108136557576640115573443503408576589747856714819943030242629425378415929973041215396765899405887861691496223887309702999370082374506145679359281251569694411670512889383686600312713221609792521255054476648490520692810346435234150126999403937742834500090686748812999491703328015785635815794972986004696247180067735551293472558381379280611324268655631498260994303236773211161647472211190159566846615374451012419400456895698835919659279113042495529301866208503352441957255060217645819043768548897196014576404663067037302321496286886722122114443216710221150323597903383663897830514392249359139041882368312891969617070060498119109995414207368704849399267709471591551593803308386534486185637023282404429563760025629255859875816830623945508546845324395295798781143388396367930455254068587841835486303787827485904753244463478600892417199076892123755572159615416599159145205938857539321016154771601769435778395205214928556259704238800912993997914436846612227857292871340311923613311785550326643767999409374354369450743594455078994248613837465737867927536814150581661213152569866431204259231545309680195691024618573431517692358536973587682395673719134406017823624171005879591992598546583684719603613371703861609828842218400636931077615564021571541780130229445444453449262738620018939489660468375889908047488438390970447145656969598898946019372531122360634485298895249217143984106783892903355220972)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [148460050434,500286172678020820400320785940122088718914426317890619278566379817250309019651,149531695108,149532219397,150606157831,150605436936,150606223369,150606747659,507523178255353082614293972503165082959743800359493154531032478817744879622156,43243404621879115461828206064211981,41945350216704183943947613135673358,43567942984996317577863393238554639,42270086674409139736314939791775760,41945587930209488362755018442872849,42269611266746657269405941041076242,42270799756893072633023721590888467,44217594224227918884573400583510036,44542112777886345611356556604086293,44866631331544772338139712624662550,45191149885203199064922868645238807,45515668438861625791706024665815064,130277650313516863535089566612413618201,130278461768362170333713658214304847898,130279922101853633253984182421229279259,43893095480028267547037878207059997,44866651141003547727387346268788766,156864157617870763629943417648714356767,25963197756440607443559670334101536,40242836246231619887554211526121505,26936753373896771997326899487873058,30830976061325863755319075576125475,4912454389308942646688569792548,26936753365434291260024493385881637,3644646608061341711345616721958,3644646609242095408873055229991,26936753373896771997313700248066088,26936753373896771997326893313595433,32291636424574613711617968346077226,3169281252668908119266956417067,3169281252668872081673844430892,2614616411533125878225601501229,2614616411533125878225601435694,4437086614293784211702045218863,4437010451524426632295009490992,4437086614293820249297304688689,30830500683885788332523516058834994,30830500677841897104213320446416947,3723878398533908730527935633460,3723878398533872701730916669493,3723878398533908756916214700086,4952064843050818288247934425143,3723869935610413541557664487480,3763492480381300689683561191481,3723878398533908756920510715962,2614616411532981747643557484603,3644650234838872628229737814076,3624840776211147409582807521341,2674044787859293618926168250430,216680227991626147812073671582868936767,4516285764802221305012859181120,4516285765982939033117443496001,4516285765982939033116906625090,4912455596463784758257938602051,3941850147122770305940413683780,3307889435804919377075756275781,3307908778618033211142551574598,4674761435005335321266384279623,2753282622960706511864854681672,3466384448673483194015612344393,2852291226636452418628463630410,2733473164185317259833700915275,4357848780225334956892925728844,3723878398533908756920509667405,3248480404358026903089242708046,3248480404358026903088705837135,3347527697054273456135469602896,5051104882929962842485103204433,4516285765982812925730270484562,4516285765982939033117445462099,4575714142308998702820923480148,215350837716757361801984392577199216725,3565402728330794740662689601622,3288099321908733349558586054743,3288099321908679299764377229400,4575714142308998702819847903321,4575714142308980677426222143578,4912455596463820795851050588251,4912437462133768681051288770652,4120135278462438790265752262749,4120135278462438794664872777822,4833217762395335503453115127903,280485769175771770241790212776003836000,4120135278462438794663798773857,4437086614293820240499064182882,4437086614293820249297305213027,4437086614293820249295157205092,3169281252668908119269104425061,3644650234838908665829293299814,3644650234838908665829292251239,4595523601084369933857034868840,3149471793893482829642153793641,3149471794041146863022618646634,3248480404358026903089244674155,3248461060364195340917863094380,3248480403177309174984658393197,3248480404357900795702069696622,4496476307207549781085215987823,4476666848432160529054062221424,29856826167367962444069992995919985,25962603507745050016945417319618674,220665883688486002845391156710414391411,29856974723800339592255804840253556,29856974723799454148540266781775989,3169272794910591342927906904182,36348603640773775629365205426772087,1094463083951787896189621329853276509968504,36348603640773628055414814773614713,4437085405367964597072870512762,25962722379003041012127721604520059,10750249651417679131394246171339233627390875773,34401264525766285732600836907079806,26936277996459205673996728802875519,26936278003712760627722096963098752,40242836263157024156124960578115714,28559851261624356414445016544876675,36997502145959059064354061806737540,30507200268063640538086415674382469,2341313509524280540927540774751361975097478,30506011840789484866328297576568967,28559851265248772581947881634044040,36348613619248818930118715507742857,952905619312796346097323524489676770777226,170161873905298692911489821609418299532,126831025493519594959940080308288466840044611865148371796449753239738668710722855751850125,181245115454917082018488752111769658049384592709774,1287202962678927056298359362745851655836206944544626831,30506011848043777960030392737831069,26611551472501989515868194491078815,35374939035030261663501614721931431,26936753373896771997313703469291691,281815240302981611722361493741374806189,5620457541502900817219817707998975871757129920,94907467463109741561436586219122267882688787933168554365518619573618186690161503924376183927029736495636922639304825937294491692090658396409,12163153856342387330883731875086823016473211476660699273479,1219673034758154910062356153748481628707092,1484759985137642026444994002446335716239624950720502040,2896563935180329289225474785376220488997157,1022703469753493728378490716258007660488676367196085224612868861444170501837552895958916340018,181245115373247317113187939999496747845973966068055,1548322419221774701202450705804505064507073423193503488678476442313985231381184758508641655166,2341300877963929563555027906908830953806207,265862394982955378107340423002442963328,265862476172014914599450145013847562638,8578361954309749943984089608922531204906037507913317217553338682554708965631221177708351508814231,281815158995077412869040008558193940888,1365007463576532866309478492432755451420145734470605211,220660853759855111717377115745044273564,30506011845625926320801142173079965,4679299418448904723346733815137937557652775293293584192672207923837960780481335265585413421209026170735139251,8578361954310599883902655851411751924428149313186436460102650115025454348184863294911143135517159,353584789282056866021444330250694629867,8578361954309749943984089608922531204906037507913317217553338682554600020861216450730958514133491,8578361954309749943984089608922531207718326210925515763651909614230235767168226955570082706725364,1094464413504470603071743788869746185476603,22342708125804237658801409840917877894853761964058430437255829568860435406589635631615]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10040323402218887144453579652432784567608228748937469884741805003959544532717832724920086404711334686123620553543547186873707871003870081923373343013700530936669286951572466497254398222950976163079015045138476200068756575868817347946524111391379800795735889875592640374773428268672621083033266585092590740045627466663550965083299891489315029956399850397233511184782969088495817843709942614336836075075816326326646890825304987147613333005107940311099289636347418146716330878629212300861468418995361127340869640197178284660873734002040802433052892858379154029040180337587531143678810885971256606481655209128524290118408920128460919892286741190804258808353789856930092009592053539305648974053820922857463115348853658418773587469671300761249015693544997523479575591629994083250172177296368858344430463153122348160771801241011259000411453881953791233934224967520827769337092179335426571068377627920000993001143742327574836865949313325718940894498085671847910184224610333463825025108820383354836621808512291240360757406875474245468977916502089460435525357278986220435458465833653620156120617097737611386361746119633145909973637302176553545089844179490005042366382579856960742698087870915682695780738818469223376731763922237510164443704147579098968280255291955421350364877510028094995670817675146067476782068861341172615099829566162579853550647543792774132431619713236141226931850727829304644332903830628770491876669126085734381750113195219599499028659298289259576480006320905706034374561779989225227358169314881882318282425230377963464714065855864083685480546865623633263922965078710685060971762446964327852537445361964074046280593097464690535896556717762619492740756452428448370540048890166783628574049946815682744197906592122460960512983155427999837688139390431690555396623671100646159147233557665675585036566672073585459755630396471449222307487244522339634753710324228216013154398535516345537192436725906863237093693691354719521023730917500039007953034802799236792030710934816764335614551852425103287657291636066830789885399299205788647298768456553606246024022637890801086994639783138238893773122614299371225779993814121600963715212937802234778853909525742296140327074894119502986960558961624488431298811939546295464141119931813395988434494492366626121657910976619567902839318542220409849775135537203063105684295071298357960301115164258022485230946858667941080740625474470879800583801008845246634052400175064907148136168234098881407136778739189979013100215158412033150434648762342690464171126270549941989915843381858216333442439681500162126266007652703052757539342864230297629185438559680329918849802776865640748545647565281134795877958401985797198151988620013490990020717576228073149276414892578137582601702991305667432756480580817334101569412389227009209524363475629354468911781938919241940929389788475799575673507742604059163143979387332332446883215134850684736295040770053471992673273865691214356906770853821227572218713902365640566631193708034173971390702561037393183837451828416256213599622417399095489546744742064329803088247311600681527813703412947140425281075622966846780244430530260620980241728301133580546556045983213852357668930172689615097847716569850972908023325823944805196540900455422756524418593900291150591326688158529449778459604102738911789031526074069956139807026204588631505275541065878741456006838859823779438000302551068988828936667757302446055067652066141746766182021154081543288110071184994839396825779900720702344886820695814315450)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [285803330275256584802972368094839118408,10544766670267242479508822560052658957732427532658234890826,33330803111802372170225484414373458104507391717954969368123163156897752300882308110923,36347989610424589072672802137446991,26936753373896771997313699174062673,30830976061325863755319075576912467,1263261749083912920786357703147558789716565,489430664312033949829572721386962806848384109024862184172232753479000356297303,157130338340923956260304210153492876997173915687514,233962301564917944548451073376853662308,37484418632984506334753980345162342,495763044556196801659840805775233666343910921704936311029937713957018153523913,29856974740725743986936147869997773,2814898823222011153470953464510555282021070,372203474579307724337596985681841822443,127827554260339587092162513865866231991440616665978986286421696557580794680879010508020508,244591987919657472651178308204752182045,8511596051213470651028030139789291657960352457375615926182673565714043906172490491089729859197730,43632599285291723590954171522522798657115765349391181285159886992978653941200486327053896237163752547009340280201607903288122,40242836263157024156074383848741738,29856974723799453788243505062517614,40242836246231324307301269732039568,1341090721102943288314092494785513692356053449829686162,29856974733472188510733840984480690,8511596051213470910405930080197868657485261063637659772096362600282108984135170368501512524635075,8511596051213470910430355415921855804455736035563501488477383262211838995436928171839426283019252,5811746956367754240596504688368149821282498828842346224631,952905619312677484508524396036461232397305,11419293828649534532254657974013750596485258238,2308601204166914234778217746422488242592767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 82975159208328532749510738808921445616761506895049738891986510764834396507651635212167187169890250205483600599746385309091242400792990706157390453833114923493375773232732009265946970417351335679811238413365508516980579572077331710430605787417459927946278238419015052324506102634610147557155052449403536420999523311964349208719636220236856840523863494384015330623157943757573033278065865810677816522158092992748988280061000678023610438887530410564198564535730367109895956054379153573647651878233453678583775328261582936698835270538472114489930843757403984740615249283623675498420283752487312480578266261137610974059025706585407485847831763025963677946357681550577483282622099969799887960073988792683063079170935623114887611031430599151610206132320224684025546423143568216875849799923801203852070673111007550809641598378915856818405200558259843745980530739428425918745529329831744847585634391064903908151232516274686697532999748516996417946156465308944017902153409620986469709134130330029010455847876504700832954740648115299145825442157137324102755469876010543104174263814614185059890235046528120167873663592237337925152104010165173053270468185270609348984810395741903054500110941138985179427741138211049448222300772249546292258427468713668566312023013401977682969736467087328884090743140329058834781886683271238492630232105298999393901455616157698306018849262183195967884057499850006143951523007010640624856839573204122804899419449899355512192061173282438415568709470352712513807338031504898619831730918129347067669235309914873316822163895126493439958279784234445877849642313621781279619352517382594118933047217557217519975898335871211758465688870589792729662568472926975237263317459890190895181265987425174214961350426574983191539841829169555257910838122413792283989903401502612239582581048515621791178944689074455552816587416204563416514248074108493880505882921055797117109055051006407324130522274652173698123380505785716157218558735583085292952754682731164438733883876635698604289058598791025159220803009796812761234347597370553965439449221180531180475279051794592858225717790334340555429527727345618894029202847940902918997089752232284050649923061445803592898341990127162528441620863989290432496186935095793854422968549075596075205295097212713527395124491522017601320680958407328465318484401418923432631203855890669646746689057544542761361683514093882365739625208529846891853564978688739850289806019462061457055333617248064415018795539575661344011551889455324181584324053716109935597910848460624617520147407703178704368702079491869748013425327266429865551400563957517416732122276899333856494766874339864159275412580205787382395293639692491912112356082871910500838138092435786191900003745349922391220246624505804834563959978250277604380043906889695052912266139883322714742104089469120636077804710281258810412553311806990204188596834136560323653800227339815166106235697421882427848400233118665750895436)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30506011840787713996916018015607836,36348613544294975356125141701795125,30506011845625926573037897893190995,157122042436485520159703673733862617460938336804240,25962752094399687247816819930996114,2341268975356205881830385713793776831864216,297767842768886324380384625457659944348,25962752094407951443202838046875051,329669314667782341296265610299314707897,329669314667782341296247582706665692602,6277796213569435513271896613199638080059789367819593194958,126832664879801548479835519365748806965816113037436619148090651141990404558753890136333801,233962301564954213651421260552936103402,4068701551733688009060728077926447522522874965570674961783947605122065267686645227,36348613619248818930129712503496174,4157629876267946847146030594413119835754186313793886914966251029640142551250116080,285799435537612702230394078295844396529,25962752094399687139712835882327538,2341280274929994897358997897899396608466419,3644650234838800511252675730934,265862394982955378107502585576793054711,26773880095735248403402004212555256,30830530399283615249887734573473273,126831207752125253260594727762394925546773392134305475932551071900504023366763244869131772,126831389877329374968966153781300031865256014841811050185579151574755578293782285900848637,126831268460539896553173006918262202407077618724006442751625919154241457937477228268101119]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 572504081246471641720963285167757940144995375324135227484570860742508227055436154465374423898998253916681656348487678395547211609476014621973406269215688182365106108002117530565958166417564979660540535528766357832166219957663597534901510948590240786994010834808268235032309689185768027818065065197884230845945579496403584376127416560154919500352760437593826759624413386771809600788528678716772278655500392741683780881221044488226695984732145081230133268055012533045676776380370685803402710479778591944841284600098092579159309684626763590079602242612395402619707737767555085473769600537174223238837199561438726152928412855331555073116314004096948551546090106611377416930754648452250056757489093604762220240520025163494591766981249515696532947687903600443403000295305241835946768936367983136504131594949347407886258036818487878345588010451961072116050141752045249621226324178721698356627292025736486934490160509531090731492074374698099651824054540760127912732157357501518782218670216058507438808773806701454036978063672368609461904494348063373790416882021945997164659880952877819441027838296895962219420627324223886705137732352674638725870060466123147543317084880540768647629663271714274645568034106381390938786475956985584953592015904464600171361547313154607786807310243449858988913192229324626292983221246176769639210706849027320996711302521850646868884947982104355368692407098337539864146866028873286239509360069397003548560322792245256924120793150271576770932810226463706053961773252964456804582740193758890110749552531065768612629278499954409121212947449472330097453050213537147221544906077688046670744604126418060942011883540273998348287997961737127867147152360904405553765764452877766976331630536117083401685113327022965646703354863478230115533293443038100898089423787730008877255515485578789453725855396459394089368720918059077115851645711723590119684613631034550558676220524132817034688850298082460997676058406910081445754363732705020524905953863154283181114227830486126109502067343287576653427211178942881138720845940132389840349760299755149211279038359304100407969009759571542851321618509211713089434864607451969686200670406745892885903215065305810544840106286196168978543973231111117019470456315488521166835480078337441165199591936544907250277162396443919521117485305516382526057690779225436561714077534104199188821496647528153381569086989029981468313278396385239428996724600969563480978078491582422882865169391468479616373211058644672916937104718937355858783678979601337871714549129189271976974817413463029963120843597519092297848844291928645359107213315715592077338635827814638375101838379066758148337287932918421704787655461532434449048185480871689890280532019409484070593617208925088885073622208938772036222222725860703553648798152338877410842788093962917709540459377173701294118120401551974787176416791427826159328231899206649918660630985335181)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [233962301564917944105729211220783799809,26936109651121710621469840138182148,507523178255353082614293972503165082997858084316278024343709650943168505716230,5620408538847735341439116704470729969573633544,2068999877609126981555367684919829447745033,28559851265248772599960081387232780,26286993318060046824709804441837070,265862475865002155865607695309296115216,8141586134879372922817173994998779313848241154857617169941,233962301564917945138945061923259391511,233962301564917944991317059540984765976,34238985495089327422093531833015833,500286172678020820400320785940122088757028710274675489091243551942673935113755,1341090720299871455868478214488672755377476238050762269,233962301564951795799709984695933476382,265862476172013705378482625205320031780,751327671079381300143742187551609514912241527158021670,210880534599968059292455863031605729264848163793744821235278453464275584784529330395160105,36348613619248819002193903611190827,281815159173344405303593612030386642478,36348613619248819020208301852237362,36348613619248819020188510105640499,41378651200962255605622576806567477,18324621696150985146010516109645634018748792920327271368699726261879553796093124237745502366735927,30506011845625926320820933382348345,33330803111803034737874776308497051841070170339621658642257461049013468401279389933114,29856905399157254167244872430820923,212690516020829156466243086382749720124,36997412993724048735567014504177239,233962301564946960096377471987784621656,233962301564917944548577176378059791961,45191318289781158529746954191281755,8511559388047523935791497350045518205752298979041084987961402287536723019637425637336814724587101,36997412993724048717539406822776414,10544766676478624438165159962418319496776630366195948199582,25962752021863252519134941310000800,1677031148742631301095789977472634523885218,29856974723799896564157659196333732,233962301257902770176578692055997324965,180786690857339584945564070951157767847,22068687851214777970012093631700648,15482503024420058229276092133276085623385911060622904222454496038803948657932996026025,40242836263157024156074383580241578,30830530399283615051696364278161068,40242836246231324307301269463539373,26611393006504373730557868005105326,862311080207371770828475226045567417779263266879826537581291839153,3248480404358008888690196356787,397739251164516792961965750,233962301535226727747097546739365715639,353583896776798888393265819896591228605,52093929536524157820609,489446787209417068313923006683855259413408287002571027048207971826101665406658,244588336937369965121498335071832547016,26449272401930184010181749831212745,236968727547448260767086522290024252662352056466834517009813839566,2814875558243352006872210167063627717484239,289791500574969112473386972039515610834,446104400660633770826768083,180786690877151461277913056608269049557,269408099157023010857464874322448136472502234062626519,3644641772358171363418626858713,285803329829580036330057194135986020059,36997502145959058812132676432305884,121319087369427989526499044688662689905019254316772,68544546014930381103228964533403216103332754837878794329055965670747000355543052963536630048600346023877156282087,2236876382549865690782156249678078078284243367615855930217420425770595417952894201202061090539,204715715923878005484186006542571314924,3644650234838908665820970753774,265862394982954168886535065768265522928,30506011845625926572996116450418420,281815159094115033863545688613008449270,35374939035030409237454178627526391,30506011845625926320801133582130937,29856974738307892383735677410909947,329669314667782341296247521126498344701,34400957516636542958292661924273918,44045678570476938492504715404254755221662136570765168216883580611346485323390416742512062779270122290635625684944072090951427,44045678570476938492504715404254755221662136570765168216883580611346485323390416742512062779270122290635625684959465790611207,627198254804636719707657060182069551562593250333850668244345658397398931693799302728351590326365428227848,627198254804636719707657060182069551562593250333850668244345658397404913219780328804412653593245415218955,41965017434389698994899431035885241410077246356048445281603365106438446862,30830530399283615249872344632401679,3723869935610413561348873789205,31072737647332144501893215534581231426883734616846150188071166908649976891256396387729245438575094188831578772698436647100187,329669314529122173022133540928552869660,353584464694173729691511836379152719646,3763488853013491957046961413919,26936109645077081469344695127154464,353584464743682867896637870471059152673,30506011845625926320798934558875426,3723878398533908730527935536932,3644650234838872628229469380393,353584951580955029456525739244800515883,4437085412451604391172205092652,40242836263157024156127160138374958,206045106139284562441307294615890337584,252563705030939839788697532302248222513,25962752089563983933305310782463794,40242836246231619959664587495087923,269408099157033899893044085076450046244453651451060021,627198254804636719707657060182069551562593250333850668244345658397398267079801410270415102394038269091640,627198254804636719707657060182069551562593250333850668244345658397391620534095059410135942706104042102585,26936099727048771907200412662767420,4437086614293820233901189406525,5138008103359584007845126637011513766400763906734904674257679634037621300574998817291953713774377974531989312,354245183993957794326849152608494526274,180789044280397931634582743388680101700,249905248999747460172139049569671028549,41378651200962255605622568215617350,22717804256813466701143979221196615,22124680539817591831485038769703506774580436808,25962752079892577412450068075028297,180786690887050145888953636101090942795,36997412994933269685059215350308684,348267877318712142683245419468543041358,2308629782568744379888528384419723834826577,30506011840789337598627078824828755,212690515951494842859830994535776788308,1039013190027549266857438648299691571945253018701053987925795445286316157760976876924784877397,281811994919364948582176132473665363799,265862476172014913714006429475520651097,627198254804636719707657060182069551562593250333850668244345613795908535443898931076697793950502759800667,180786691055417244786286724494137728860,233962301564917944991317048532981882731,455767690506018993347862382,2703702151933648721566110949231,26611551472500956462171267321208688,5891167995433039395486789239434255640024229228837864938614284780576627,709263690848582455578641410205736550992469161514845886916626489207,105262288946663110514090840460802215974750161441340379671895928,25962752021862366931282220647489404,627198254804636719707657060182069551562593250333850668244345658440969032202721802258898415589845813534590,233962301564917944548451073376585031551,3723874771756449886640411516801,2177924134394696958790757577728824579727235,36347989616469661018706706166718340,29857420400348812579478538015907717,22068687851210498055109441380163464,30506011845625926320768148233297802,348927703786425697165992489281344610188,3723874771756359746468746928013,281815159173355286373839906644562288526,2177945402286097666895687446139895498153871,30506011848043777960050183677714320,30506011845625926320820924791431058,36348603698803543262561294213357459,233962301564951795799655915099240570772,4912455596463820795849171541910,233962301555048275485498986883753484183,2700778631646068291820592621434194481291160,2700778631646068291820592459300206359781275,36348613544294975410161736666750877,15482302916689403681633310584507869487310133284319869604058807768522786707851911110558,30505942510102213065038216379015072,249905005610828589575067463879359111074,204715715923878001794837172006498738083,29856945022911246021895213595140004,329669314529129429971270148265547833255,281812643986184034713948628240204832680,281812644075325390720066467934923661227,147921341859509855069545695860951672047314333336361589561803488235495298692481385228650257339062165421,227315350190566762419493051415436926895,4912455596463658604682418626480,40242687687381390667784777257951153,212690516020814649356425727430185983922,10544838505994917615988695301111162089145938901406823227315,2177923469780758495919401224712934495100854,1287211729547928504647561370817046115738516938911129528,25962603507745050016945417319391161,2896650335486922270927977336381814061735866,25962722379007763540757770020626364,281815889647099267244372945263656181693,265862394982954168886372903193915432894,25962722349988821341376621411344319,265865153450081387399248813215248293826,281815158995077412426246040418568642499,265862475835275876673440246468148993989,29856905399157844589160423312859078,30505942510100885079679265815666631,3723874771756197643273661882314,2341300881452504015382672551962631566991307,2341300879343272075559443289259857728184268,5620277838513471104152997434859958932336877517,281815159173344404860799685675424423886,285803573386873259675482277098955415503,35537218121317955232211248051068881,28559851265248772599962280142053331,351586728002387962581041538487933837269,30505982130228837633523022038736854,180786691055414826935007816193742741463,265859879686846609259625981243606704088,26936109651121710621469832621760475,186104251986504738041974677508349730780,343610791803286033674377261040223231966,23059329904700641910780984190823566856069160927,22068687892318255800852101250424800,54455112777958980427745,5729408315430650487195697128448632046614971464257361392378514083422178,27422946905149826026989546490666979,21905774902143333542426947486851044,32291636405231357677767748917239781,203386325559850936588295129537867522022,36835133924361464179372770690441191,26773830558788354846927137632526312,26936753379942138965160792841166825,3644650234838854561045811732458,3644646608061449760358647898091,4437010451524300507314308259820,3169277634155644652601455583213,4437086614293658086721343987694,3644632100508784434046025900015,627198254804636719707657060182069551562593250333850668244345658397398931693799302728351590330766159093744,627198254804636719707657060182069551562593250333850668244345658397398931693799302728351554297568409264113,627198254804636719707657060182069551562593250333850668244345658397398931693799296682984586461474153668594,627198254804636719707657060182069551562593250333850668244345167666662377574950621900640076345076791484403,3723874771756449871246443421684,29856905399158139755075597758930933,3723874771756197649870732566518,36348613619248818930112118437978103,32453915507237153225034192329908216,5476886125610784634690838175737,5159845313771883211573554454522,5397655544949697129464526446587,5556111869978225804651614347260,5516497788721093635854842372093,5318275039185573230972252692478,5120233650661538181613068165119]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4304324114252936141600272989375410477050774243171624036887072321693166145424681884335209318107990716940971381999334475065072664820747787316273901915734791182099125907536639322155177958990289937346930896077371604102314865596205726674978017412195307026729807877781445388351195458695547290340673753576424308719498660402032531608266086527074004081558877421535703610580923539368606506280533048931474836724544543006776677308281787543777057887552184058122823821777244116863761680217721891182830582905063351876969898895570783356670470640372242283679930929545731985176078123399145180345016806541423917803236905008962842744117060619365508422120285111023718769306963803288024799604100466777697788312340176936069993139395314895785292428431403964048778865158261731021529178381209008497575974601690114415498102145986323001146623110136852310537977306260408218359904754814178578795280408885897598471317932751288246794937307616849716458320228795678327003304537511071670407228754467939270604062551681940902133900892511093692505498156043223222638217897727314593528680499315445256699391598741331177400738222889184769535163695186942085964078822152477674884190441806595672237351068891153224926937748283965311665328781994618012528072561917103323186868808763601928318484318959800944891521738302072658978277639415207354618085997831745503653912734442719250790730263703520872994938474044661629172418027425281014630372281768460468281907902790051846458955276274097289919025749681391876270169724662503586461022250450010690469662427114361573596009225640900020083103691180857292326511010659215512249275903862534451853804224437190482348724268642324191206450068692592684155333946276237232387895241417960766271506092234863249713346663623576336969355745976859196332450569173148882324070285391641565837036389350507390937534034267895717665296410459467147102644471288523239473457266775853730753653214259204027374669371236868463441890098991963037001492478466471755645483372872890820248279945034364568916532364965549806560116702047877982774346533626693538289963166536743218786829523173203845464230204517384836747116885348005961110846545901422931587237504575236774109047042670151327514417601420412279580249701406372553831485076846058524647391958277595892489783562635021060853765957837725312401815579300550732069592078729516564927444850354077557012253710088728018452078805951577671906216243759647640173552021767556384890142703537292132759696819519905226231932016445024959638073799022463180579694270753378732155406968075830763671554389255211259863272149157966430152106682290344914306175115124960263213507788000193061977340384600671633251150702130097596983472426975598290841848296217113675857539182981929038640303409094278128507385291625646784257890445956887766817180179315313531791966148203111075977572207048653851848739132283705238732013127128157539315357287914574547783331161112968833352031820764661356162740607006860954221160348613511268330790758919564193113814871508839897877623612099711077250711884127607038458766436493831529816680796096385664589381626467460909367650602214881529772206827160880100241807292105426127605912387596452620224583372744594855941965334257434457522936308406470880478516206154870732608464763273551206227060096117605752347742778933542292360918827842063910557844158720314441243622638527924010982016708114207978735210241840994934213679967682101136556150179486901904989810839257747622218060325792861984333433916008490815703132363910343841648562557047966842050783611329048316035485580586572062476586956873525096125606051060227994143248348679827692087898646558099025842986087080851886008399235362038783690501031214835035778337209415356987699048587872789200854881844759094909723818697480844891920422011549092015512618137138066121166496566865566248402645530249933102156011630946995360170713515639843231390945817521497574986404669703683096555529730674113612305543159087274)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5159874335076400882013458014209,5358043881839388128300522250243,5437269626206829298261298421764,5476883707463961467058070396933,5278658539781617894542712938502,28559851265248772473837299709255688,36348613619248818894087720539561994,281815159094115033715935707226313072651,3723874771756197669658719723532,3723877189607836898917606006797,34400957528725801118401359754043406,3723869935315211555790528487440,22124647872710854139793449264175849685822742545,15903033485536726505748238111875090,15903132540083272745814655543746579,126831389899588596198688999302692985581345919763031039740377308392838144227082445723541525,180786690887050145741343654714395566102,30505982130228099313362727255842840,265862476172011286936547585587996532761,204715715923878000761675388690687991834,22068687872975737888951016173576219,1039008714361270011693298016362978296085691957054684431549678521164927048569848852745695797277,1484759992229295328476936901707767183290829680346144798,163707363317855402327695093332853109212567240613919,1287211731688832716795413882423629771671471279035392034,1287202963437332084736957993318950218541094544068845603,25742252758785163487848616092725308748150410619353615873377744942555201037686352912420,48552154674371923910695,719136718192509691831571225301080654022365576708647366096718143528,699390663504655219325711595110392447962572746321044407736534835241,55635704398676391731242,27422946905149825990960749471703084,26773830569670458164952863059583021,3644641772358171295239509680174,1889932271124798833360546644711941486314046900929705058533348128283047293229473841,22124647872710854139794658189995464314997448754,993845969037969559076463646693601009167681156938833971,5376638963953664962978895440590794673601972823001488093644301256405669178869658245711712920887823881084947458567035789365,5376638963953664962978895440590794673601972823001488093644301256405669178869658245711712920887823881084947473960735449142,463019872417034871904450886466819516224916795147152992905246718347773430342486880823160138103315427714765988437270583,41965017434389698994899431035885241410077246356043609283158967218520301624,8141592122286250270573137435448665654352448260348659736637,29858014665971545108014037271486526,26286993318060046824709809005240383,233962301564937288689874613543615078464,350923899094260177253269396172833103937,21905774932368840270103697900544066,26611551472500956498200064340238413,30506011840789337598651277476896847,627198254804636719707657060182069551562593250333850668244345658397396937851805625354542162536189931921494,30505982130226771309921205776719960,26611551490636024402067829469487193,43242770778445114142980012639428698,15482503024420058229276092133276085623385911060622904222573376968939676789182977646684,627198254804636719707657060182069551562593250333850668244345167759232474063131159402321684318550392676448,94768242789,244591987919657472651088220817162936422,2896563935017990779398043879188531699064935,13045727517036719166927110706241671148081301497456006078568,627198254804636719707657060182069551562593250333850668244345658397410230943109385933054021607237886255212,4595523601084369933855957098606,15482332578464701425601466389856153768594832800235884219315036806367687779166648017007,102285484149,102286270582,24989711416489013764852949767594108,281815159004974887521045105129060311169,233962301564937288689946673336139391106,180786691213895330036846605238414876804,1481004571746467187767210688394810408149125,25962752089563983915312908680470662,4437010450491282843585693622407,329669233399491015512162449047757955210,30830500683885788332490530710003851,26936278024267008336379222115623052,110285931953222798264412677055629987372146114069757429977456784,4516285765540217175348414259346,5138008103359584007845126637011513766400763906734904674257679633591562834479083147394374825483522860669575315,1595471651057511637145781069908116348316134054427730068,30830530399284353119661683441016981,30830500683885788332508126117273751,30830500683885788332508122896048280,279024077878641851094012530164736794536133612417894629753604080151185810384239704998682777,36348603698803543262541502466760858,1916619174420085140206771922860506130194588,364890367446768142612498218911770255519,3169272794910591327533938548897,27422996422752135257797150006943908,233962301564946962457776897199837290661,33752148201164298551842643976757416,329668097554835392978500526735466340521,2341268975356205881830385299460412090523818,40242687687381390649757184340435118,1287202231928277182200142455520274339261030427176411319,850780496270947030184113091622970377538553910440664842034571485369,4516285765835365080527230214331,30912610779272366369140161559666877,29856974723798420806612965607776447,30343732759337937730315707165122755,29856974723799896546138862640341188,2814896166957044781165346664106196923916485,36997412993724048735553802916241606,4437085405367838472092169281738,29856974723800044570458016686973131,29856905399157844156814854253355213,40242826342711010006213884897697998,94768636111,329669233399483758415451884721966325968,29856905399157844138796057965863121,89399795922,343611846874858987872655140025574596822,19179936792281565749173969120292328886955843799,3496097431895658550305350361304,26611551483382469574447648922149081,12849113144633727326005057152684118721196913062256237158618,19180029382980763326010922409612572752151486684,43243523518530599723453031593025757,1921986594551649649267268345641602916655328,356909400496916180094762251680888398049,102284828898,36348603698803543136440712900681959,1922051727291380289608230757603231918039288,26611551472500808888218682208198906,5138008103359584007845126637011513766400763906734904674257679633591584612551377433367456264279398938985996540,6917763029367879500868551622086361428166021990313085457508728512905463405575272237995318564299841512105156872,18056804426208970589512275298936348826728084015031095261117953753270436650259491697900304551125258,3644646608061215570974169538828,446097317110909466358948110,24989711411647997950219589423767826,25151990495518135063633940775215379,29856945022911246256150563133104404,149024512430268896561314660318282464072477076263000676372081652339267389998195698784043403555886080279,40567315194272303165123300609859864,40288013329350044786969,30506011845625926320794537317671194,2308629783948037376709519607059730924839199,120974352219143707451026935364485292321,34059303953626897680078088875247211732492791871042591801355511104729031209733592457513,281815158995071367797147947480680505648,3733735970368301969457898135858,281812644075325389539402783025867792692,16713943599744963244903822275420469,406205100280590569048642551727522112021106840532154732106891609549404172984630,36348603698803543172465110799098168,2308629783948037367038113050142697527189823,203386325648982618826492602999812235585,3723878398533656491556548157777,3248480404210434936088977514839,36347989616469513300632329734070617,40242826342711010456573848172536154,157130338308266154443240226799142852143397593162079,289791500822561956476607513468725764448,204715715834702797636837746145348460899,47371563053654512607588,3773350051625434138254670111078,350926332983410195683655685715863609707,26044713632156326664020482336891246,29856945022911246148011396324303215,348932491296809660466281005539713425782,281815158995067740428888890052562919803,25962722379003040868005932969009534,159517501897453097896885473851262935424,388068877769407265973051778,16415090826825213277970147000060749493430133127,285804709538530755002259443099572314504,25962682755250377268992095346794890,1592496034482283723989679660303898511427812724248224140,2308629781919687463113195265973909365989773,44866799730080611750315052947906958,115709616527,895967622964776277878197247559485185178280644158741937513278009833898690087420108898957837256073616564628,26123742508572972949910,44541984052677983956524303715148183,738882772880364164337430855491768860082158407096250324456901452187,6052927675436580764374970580601542263986770254183965828413303356137885,36997412994933269685059221793055134,28640545140307069604022170619486626,353584464723875827563219733036420637093,180786690877116401986188172019386982823,212690515951475500046591039888205816234,2703769857682865580741826781612,426754503997075399563649453,249904843351555391124128105038241079726,5416986618298772909692269177653341734138374476014444711032280309047809155557189659535300939845503026683439145796365296047,28559851261625537006045940329488816,25962722379003040958084526076076468,20690395307020363406096616950210997,115932799932144970513895587126861382572611650947487406214081546774256001678430395255001514042352476598,2703893177414832305747809313209,18057623316660871385708424519282940406093214910071548649616035045636175379650869381867446641893819,25111423198109535113332885581654124277511383157483258131882430,460617562613519507898081729,3268295909090913988742438035906,44217970634167796698663536673530307,373574903601266207319237060,138253748573827632040485981406441775557,3763488853013203693685460869575,250574081778457597195904783995239506376,3169277632975053034082530238921,3248457433439234608620227502539,28559851261625537006028333647438284,3288099322646693184499247096269,3723874771756449818464516481486,29856964834787577992552119096746447,30830530399284352705286530546442705,2069001871613459173593639282677774916886994,28559851261625537006028346532831699,3723869935167637605399876248020,281815159173333524528423154010167714261,16458891953818143886143477998843851591206937046,719027789233926692340512193685375766965580715720471299175245211536912404570192224115158139760326092104152,19983776307063703390506008487597511636887544282,136925088099223546697522448507526455771,141578684861917544822378289598755250652,273045939151194106089335117086455380531940844268349119838100158277813800938131153556349405,12848960464113831284714535611809212740503681601742701699550,2236792333526582117085489887052950509180898347905792626124625728060140274015996809722562093535,269077613150453358569563124838664425634045343454836880691650325643894984098004442975314400,13462141313365143617471599815054015888952075427289453175265,8367254152213181287015254459643947278238861674545750745940612649125595172010319809037170456791510106846274019,126832664776049117014229746755797693426777383408622831390347429640842628619476568773861860,2060145019191591904061881328101,54886124724680681240902106699206549484169303988236318845800396624256836070,148883677931155638797698606565929525735,181448059778641439907432735099429429736,13144250228509732085025277803941118475626628276869793128937,159522937622851845069989492104033247723,132938378182530959275584872833445011949,1897368296233227647350265947002049002780474240331216882706955106132026850951832046,8028758316631221398439829035508165547103724019,15746111981151217004351306873393275298763612661,53063412038129799868486990769301713636237820908843497423693375308489257880001785332165255227772973937835655668214,426761587546799704031470072,160784092488722312939297649208754659926335821193722,220660610093621954070521570096199377403,1388512244670724070138023495692136429822463]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 563882346671379280347051117040565731029124061367561908574629827862740007177187071055020636303768271061999319523943172974666749343930844264077846600047195137505423102915109432916236671175670601362746468105899764803301536154861657610639806691122603368677371439329815272822272199381226928709952878345991471432389118755462471228360383221385246196764816658711254447546863415099829685389772911042681684777878826476156687618357372148098201765787919242626343216381444880535678744495573219197016580724456207687005724999503895792006713260384142084479381319266206700425220520104456557192930656283860329720462711617493289762918290513139434025933982634413989241522311020855354235139127180528392756588418277985695579159917178780200720794947709896642425585943898228273154277537360341462367585682816151035687675499217843954271554399347215273032618978937305188708151173205047947799463449103175771649999347817700178077874986460674810965470213469244926198021167965748186550951458680573735773264695341673167643029364118498949062810620761170122490339019969156041438102572611882021291032402471928137045407172291205737692697080259873205337676674838517134073268790942946626305841770145813635697051895126996551261903755247931675449231104501543882242722568937276501167245510673822074215788000841655596127705779203103915911521506008702168942761456948602561676336357031537751282135175891615408995297323795268211430419282676354238384796235873408114165643656768728405880605994123486791933598576087642947803639281987400350317789440090148164852564875330808227867559098782902406138525060632658456932516112420697908413187094859501612700433514180932081162097534047299665803310530045822547283676600464105802514663799152779975127871922319434458313170318982776200066582174418131705253723919655536366522891550577602986738842042476866808859371701729789565631226962972767309835075479615095959776296826227439589868431253419943804875602081152854621041960126499630999846523764258061326619212078410521216786363340377126944210468976935725832383400208973221934008162433994291224235485751254784410794276815800474200133476962857781518106344626855515428224500314824102418835543667201251931591866925399429757230838506946959891306630345449889535364298810011766124677692412903351154440892720111257703813363539302120286766310946763455760830839565695974483127272543121199586685726270587234833468108465328154584186445554127516173513950841858902748523763000992593069451938284317603361776475145463640906693092320553499340678448164297812865429650529633426075647307876290630091827672085394288354961075472380328951601180131309967715633539487901260792190596673842411766055236908021382822911805871465878305645941774413663852420875175285831685423138888598461013121806125659168883373839843672832897551862234660296884434789242101880882609136115651219060898995591697286801160121607286811276932759317746880586193693788579451451070923062559428764430862266466463527568174776489784433130151790444254517703760017641321351507820366785812140373335452092725338113825425145390108173304819187304722285169933503118398249936961473291359754542193487137700488075542819631752266496691512088587921147058614710989096047604705686273644285454945591985235984480914325222729971711809865642532030529923613048311743426147840655263791112959849076271232861864973741810454216125992038462950282006277625705485273615673674066265163417790439214554161920281228097762403236971654453351699144910142476229167524256014751391073751372798467194835255601191957338570625527179461448277619515062379924125271786893879434263007096058999686820608385151762702880851785111699709415766012673275924035727824171041916807757628357472575577012814050897828257663970311030006813695723605510144922594490135749419855518190152537836743879198805880538446932505894480169052495454175813496977359458529704465425144698352152603071045677883218119267782114159954547710287095601070319845573799023105118018928567164831346136813545103734841651394926348550900361492013077343681420659915929159350639725025466575156970133182770943834976973321345948290071181662958947939522185905781865837125446)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [26611719850481367213785215750382080,285804709508811731431063030512051757569,20690444829461180379097427991798279,3496198979155406643385023734282,30506011840787713996916020431528459,696981374021346674534600306441713573306893,341258444614200913996833975057638725687079334980985358,680645160573946205408298928809460843684369,8762912169371864912962428359254547,3763488853012987520906568311324,19473014850163799940082901797347870,1039013189845394383769894137495248303312678293379962283287730522853058922033980589355244298785,44217762628805878349397486129553954,2024940591987773323890475412415538483606076252312048695753143738762514167411146250055360717354,13045727514478734424337981042334009654467327545787353735725,282480259840127418054408643319870988849,18824324424095979590810715439768114,44542469366282470133262180394639928,43243335325048703648575686997058105,37484279964356260222626800415056443,1069699889406013868998261842494,343615579006593158382684746884321714751,9991414494102374362094068463009369012697047634,5159885217327112643771672994388,42269690548109729736927379731915350,26936278010966315509361283783074391,3149775532430080288518764488407366680083536268884411589971302930918639902936801890,1021393329127585606324922156707790871317760261307795373847635890406101914698653037028891606236267269071462,579284300198148244279009890291325492694439033891186931847733027432,26286993318060046824709805784015465,1053711998972627876073664464152440909164230584576647786,406205100280590569048863222104478926358876574331306449307311008415486085177963,281815889340101017833975168745608585836,32291636445128713828308099138691693,106066542606493086379902592935316510124457564058732461224698478,3793058794840349670641261661936185476914518385845477358322992528476232539429021604000235887485049945196370945918948713076,200727544861498903604052904536343159414,66263839466624786080375,126831389899588596198688999302692985581345919763058264988186975039746960003291107741147768,14604573000963122890918333606109823,54886124711510618274231989629594348826494315896047543104584325963963441792,14674587319347498625850054112343293144648622725,163707363317855401759698490329335854922634412597895,627198254804636719707657060182069551805242643767333970404805925197773503117306083581191295913241975300744,2814898825899625960188686343058073974022793,348932491227475346269392866984326144651,289791501119667565757524818067067642509,5138008103359584007845126637011513766400763906734904674257679633591584612551377433367455526283535201037558415,25962752021862662169265993107382928,25111423254985698341095803805211146194404319159180538088333972,28559851265248772635991076624147094,1287202963437326636231403270948787185835954454936429207,1677031148742631264827867779045775517557401,285804709479109633116561196507926569626,22392612161006856970413618113946267,285804709201811064316636008327815832220,3288099321908715335158465962654,127896201647346867409199607614884408111261188235936,233962301535236399153582388585734087329,233962301495612646489965377941788435106,233962301535236401514927777199328076460,1303829857518847144328819470328757820766366549329607823238520235016430366629215623055568642750,25962722369331634527283676212896500,233962301535226727747097546726480323317,1039013189845394367485637683090663109927768684017787422256765818241198038131085072719302206201,447606166437992490392351740450328299844841674001001433064397710077,18324393548121149890350433589394176756844938431445045652032159263979889808556756958839191418446594,3169243775968500065764688536324,4516265213063287851902735524613,220665883638958728981813157163832845062,30830500683885788242436133570355975,16950243382032016258489582540312572082906768139,3211666673355196745085684786210872366706303757,121318374137635441846346189523385607780664565605138,121318909317378671503323434323914412153728417145620,16950308711590272831140363584301844052973495062,2177945404801116462586411520497713007829784,16950374045804965079883689620322243449762259737,30830530399282434243902862874026782,285804709439495551859429021114890134304,22068687851214777970012095779480355,26611719850481367339888204340011813,233962301564951795799818077683256173351,25962752060549764190503218990457641,3248480404210452950499029426987,41657212701542484908495824521043587771821920985900,225985959965216787201858560815813763885,27586176753566502289896292148355887,26936753373896624423361113792881457,233962301535207383605547890398465106738,58752733979435133547250044259420081426494811766180522652755078771607937847,1287211732447025380456542379216689491182803934688584505,30505942506474107620833176582923066,2015935775231380274365944519738116766507774041619349262059597633984274179582698304,25963197756447100751516811624719170,281811183622982011441178835392545432387,10544838512208173093143353877486380855474323731895815512901,1484751216127785373920747068845963134423286490103030600,244591987919674398055266631612733236042,13070103765463135331502226614322835946057890073998031692620,329669233399483758267769845741233021773,1021439535233010863492555681809114826901509076199961307658448616676051768387357190053556452439415810433872,13045727517036719101590237639160722680409099958580824580945,289791501060241607873256039778228806483,353584464723875827563219691251489121108,68544545992531019569978715287096838931241294132773018055735926658872305014121318984307835008828152535532002616153,27098418457641015708441358163714906,58752733979435133547250044259509284407288934258746665525845672217631859548,2236876382549865690782156249663267934568485246123393463228458425778300461533102333245500171103,265862394982954168886102676221156926304,121319354978374359577964099074269142554329829450594,26287161677905389636427190722732899,875470296023690603337077613609163003635685504832145675377007272807,180786690857339584946068480707029902184,183035108204397295932291548351029052240400600334694112386536040458458251730563538610135918,22068687892321207279888501615797104,329669233399453534236691605304192181105,8511596057678855227530091072526209352985104658793813763415395817429754061868940624328840236344269,137752105174493358258927505133664580885236662477786,126832664776049117014229746755797693426777383408622831390347429626334780788237280728949724,3773387536591478903402006684638,75535259635016297304190230833849068099305893843303129915630564,13915605834217841794493524190563484972930485105704135504082081439780774896,370207279429898133369390956812406268913,1780243502666625786125631675527814663942548445827380932034885572471018264756805840466574101627434007519259381828810364013663915975679]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 258723121161029491474583643388917980670551490781358802564157722654245521510657326067000990115089958454561871572700771561352631991120768366248233829003168960408534581861297969943538721622621102621462374087996396224285701517743551524094156183694818735893391259764175667805257586728260591174572303167942809683619556310829736080393013507142877211393776670961577941132423495067949457540521409075096402782690188656590393173853361784796318587405655706219654681718536314768551170121594064669656869358387324703506176866037037577539743088754906898571641816331389206722661576885203892260483754743026417579851185335055699249937457790394960071232246429720489418886760106643700739467474007830840130932321426147185242004416425272382951310014105049073584186334784445832347556585657212552909559610759689709466617193436465435093667508727742063652221230947244980506828533887154981862839228881122393425419365844702594910976901720005434921935381599055460399482751422696006626606209117652362571913429480408676680955451722381164864849836722116807940969256902978572832754404604657071195794484447653782425914879558861278009342603739105041545238507761939389821810638141238168094721421202210189749333443326756246823429907541430845171551559675732700736241599651735318464428572402830777398024881015858346795001695581490105486484435988941375739552050320905542730604047235009926284701584940382968246256930930628741641177911159956105029339311795501281046305254164532973227208502478516936901502943836526611282457092905163059031145177885748040813785825721710558163673781176222276295241403172923712751890584507349282966689901116047527012935326489347473187498145999685002036212328886956795027482888464592574450203678000007308040010648438537613775072363678202762778897301753575407702236658896852301754690720956927252302018361157794506046660954697404129857821808133881143804812888281075864721772712462200103777156401948236019959381728937277335236999797798592276539891050679512690477571624514603057138657986015876938014852952668955022154714705786120378305575824911474448507253263409020732643063832512563056572873288799527952696253178199345221781995800210495971617254653089680122471263642717825825593353351158501313471000990879686847979287476563359500636731988594017836637729566752203559747841694882973362636879993443707476283726591718491979196450425385435659067967576612618388073225992141669334621907553921623844993396332323857080507402744693986283966186523785123242866680048967357968772999529385007137531764412905765528672239188863797790145224892897330480954226323435374590564037011755324239124261134160947112238740068128023057958442211596777754422794858999512476165276265863705302064616539229670711949810462911917265729653528629755233846029238115774372266075498286687904384259725292150424133632935779031422568413420858089609991462836079288492552318787635257039193186013808317442753492091835780935805609352905621197073299367350845160677212389628359931516916131893623609397242292121842452236401608502831067684137183099053281537264395225957948578602380296780809223650551947624437791220070684136827264976273772736470020836638699473486329776129364885351127222591486832861763207036082479675044643311691409111214373307903147297790451877802941409771762953147232393034206361090813007306914700563590744954449031790551265381452916793529280654557439232619698496031741870225412743491570982488475205990)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3307912409379988781548408611952,1039013190634625882266856820376734540159314533544166719166917380039712411376208910364908299378,26936258217225494326579274665305204,1807694920474369447944018356864619631518838,5405888955424327879180225206121878766417875115744775590715136798893176,244591987919657471765212089342911489146,5405888955424327879180225206159993050374659985557452762840560424985724,252563705030939839641123597313348871293,282480259840117746647797676485285160062,29856974723799896870402433857528959,3327763354764529756034357711293475924358528621074578223097456670071836236831007872,10397647096151552313887263993214503698352786783934171587715,361890919476787608499747694314763989225570102569439621653754522415911674586254,29856905399157844463046439606854800,28559851256788653135966705682490513,180786690887019920381739585985157637266,3268310416200443119517873317012,121319355060043456867103957465123348651404796470422,233962301535236399153420252389999158425,2177973983284185192088931761632634967270554,5516518345920857878089835914398,43242859934308968200162970861479072,233962301535236399153438266788508640417,204715715884220399208252957143729349795,30506011840787566422932642013619365,289791501119667565757524826864502842534,3327632180614958739554768046264851610918109523893979744517245526430391411493315753,225985959965216787201858560815813272746,353595011656118440685056017081438381227,153394308033382977849062372349314690925379325623215934625276973997952709633142182159453859248907756719,204715716399240931513455381263373739185,76562286963456630823688605979256537055980621378643880400921040974934372262561169220476608777461802164,5278725039999900685954051056821,3248480405686282557185776166070,26936278010965872715395334322431159,3644649027093734715106347230393,4679299418448871348549299979535638063765066868848461960364206003767296558308237303954547431775825685314118905,4679299414620748667066166866039530677953245072306921353800460984380400767613630208149078551910807820877014376,10397712948859085519284512883167426612877940753313593304430,571203541823821836887831534839020452102454261805065389190669520653099757098349634201826186948328267294144,26936109651122743585088175274862017,233962301535236399153384214796618802629,29856945022911245697644836249052618,3644641772357612848886253528524,993848156205877428237341806108847068824440280237319631,29856945013239396743133605307786704,25962603507745049890820435007546834,5138008103359584007845126637011513766400763906734904674257678537465356614374188780603830989071270459088152020,21419521989665897448954030291264982,194748527886597060954438363504550474099199276328408,11683906018036987778465090159257049,30505962323187766345569868097267162,348932166708926524136348511668171515356,69726661140237018369594661026699211726876319332193395801876980247742592864108189325308606434201052653,11683906018036987778465090159257070,2923872924840597328651607569360796778833391,4516285765982812921316116047344,40242826342709977006577748664559090,212690515951475500046591039888205587955,329669314667782341148691582941773866484,3169277632975053031883506984438,25962603507745049926866827702445560,4697656369089957581846309654106548838711930929919345182433491560423456868959230921672911185364651901865534974,233962301535236401514927752997992441343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 316732052900871974284973866691625740308547863186904048229035660613758015498860336122862443654658379418182214275153802037255323639198975526661132487373273725311731509979446996233051521835565337738508582890949279134252752323703969043985089053707367854153436845150341017506378296659871185807351679128098834933458293517813365384182201000917882845835712437462189276655231811057733308852283155565640141283511845607248102271329752711191650475778668174535376078601131476933106639244464265184201534229737381983201207178424974845504617197974576241421622154002325130366989359239829407040141864166965105261026843664652262634741198551316176611177415625676065090232377343392635309689419575259630071061027200831814976176676319276490212919512419181828780229076747219393602293427755393672361287945197121867127651735281808913550615407935061064473510067565943746312908048217012880289352133899044903666626215030138017617774250372603443388761816257553176362350461234246334996923811081521208103555155717784630624922762020089287661473263610738558372079802016592741453590646142478647074708897846539578143290446394611493850096674359140120990507119606254453509730130995044303448289997132502055789475660552542976974820194268738623545187211426907446506028868139923983030288046838054532630332493144338176059981022053175043557734976552405773353895979930645563670644325139266966928666436525192982339111252125559482930697501077544647566977102103851023434701796435027452696109277294524347745358402033160191600292592501497742764989229932372393158777122794233920912255140544393881060103912432949275529062814302496964388210543296098204835793390599923835293688855011275822471248434591205620784625108664682796348122231394265137316788428561459497206729541552999234818866771188062848808653237358323229598382042354550988099486161554432311383768429934961261566538478804912218728147436756927954965454271579517898608367717420979311233138373577525312746743083052289956767824999635595985655812255604130575046887642273974813388635759828344435056252175655736868637146661294362110607534110531260527190945775463371118974558365919666204022128187038922530056612576567990253594324502661232299537823346498854849967221834071612641640034013743567628728584667323434277716949990758419605947454752749478710378504768257230207684421839402207302857577935298247572232906326369915897773253992994297012023987295187313306107451717639350635701562539827769760891708203327600884780422074955972465348881078448961928756310968387150984697946115516351070411255791890596012263359993815168257767810951115626890114606864496027272789870891022237215786808385110370788633967496562332829246270986645191593482186707028879453339495461503123273008953198997365752676613031178744737362214358138976655280537460445953152594173992681974826293395360799257275400054715221834098236530352200078669365278897791706277534377994701334430771955527779757668855554940736773468638546061313201431035933515502351828538653107341820052620921500309634378273294794276364605895383091642106493595307934889610701979431759566112145)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [29856905399157844463059628914550393,3169263123504034410500541163225,126832664776049117014229746755798012203809546473168931955004428258212776151549098303006430,285804709508811731431063030486280939231,40641958125747388210002295137492170695315602812178899780232367216374425321,406205100280590565633703039267009158265714451837443600992558440218845812893418,43964751262774238228384371499401919640766698762408671547545441879163197840185413689570897645525650428322370653688119827736321,5376877839217897864166669599441355987347518584284713566387566952042315078092368562718185796018737902950445048521539299105,36997412993724048609446432386328354,4446929681232726042436055836452,14986323062072480191169154727431187548714151074983276151826231393873968006783434479493439257945952,67494490637706816151556226460452855418335861643608502525699772514828975961415059649345109775579644352071255304082,122767958524497757726057715527116288399066325606262998235760487578615545941286502746580969597207422871,126832664776049117014229746755797693426777383408622831390347350410262262715909716880500632,1005715116232685631291864805598136634565151339366506481547349914244018553973691033001186922802086599043007,1592405421380714755518802917125769275776385130293176256,30505982130228099475461527515604938,122767958524500244524742922105808586093158144127499481850646659934558282534131964130181981609832589303,374374591128120451822770202720604836081763939539544579636332223676686196359217973417428765687599327287645245597015932612152240127]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 34366559231995230231188781808904138677972120904340565989462734157456234300958277185979348008579078977407524825515628930833456434502393190396905327899293853854404435962514592019278206719439288648838208660378736150668660972505896271860529155907243009895618572744648082027937550096925014232411355401997384251635772342162121898850299512319682548393677677943960962714300417818948007564745734778787476350443893302191231454592517721806914604942994148679604832354146505239329088805718990923772804416354829206735271063741499347413426879184644272061362524341632304797641689147533429621965648035294051683500191011263458949470259754846667566615027909350571672588293026083717712148178790479361953890689610673971623459039208547557082913805634269973604094291828072944273939293034588278270327419175465830505208455434476250691223635670856406807158403200751611768242652130263440141522001633417718494803528025262064036874534208001744065139410276645100461330730545180678515196517490042222619116802117788591406037490812625807350996540149049359523618558675404424902425895992082903434397222094016584017351424351946280215479525441838095591286069467848729046712042282926524023154427269333699356239408052521836978247089859719688291843535681399938260909772633610917182085176535255442756332332734667561495693101579222392109516804736306887038883734632126782396345313972014642705486311473130329509109503787706002293500963870206452615847717521653541381843550823234741612419484084099710386242617180333398093378824154886284891064339921796747384171008567536886515742105336277497045429587046850140332568026469550947020691505397745705651390183503149757496520404779505132251248049878267775815339093012433120929618254535038992465217317343694250723576116149129677991386468478036668454546839041248902119150439158391965392918568964278343112257587190833917042099647240800446941259154112251520313973095387397099246921826252011793555471486603028558180763343127642063577049254986835933902629106219628409834787406937658052481848920133300307683910291853297578355712972232340205094313750555825853405999517792127308979206600169903544039653404095153365976699324842380860538241568715897517866518531923671215978350378551720121440075062447870645064510807733194048484103188206921481057628915434178475031639962472857297744277713693043666280820608253015751172165812476777683803651855318802697025196634672950875397078152667261071513018558155143792158633403014643133299523104984217153848492973208762250604370644146688009918418787499272477764286333924149493707463061586993131851618922826611437274225217742528179656165742154805252678138931691345763726759523755473589525258373509966556312360629186715173153070682908396703830896296460831796688233189132467260440001127387574238414767467986824714223048176887524755142209394818276754086486517662825523763115419600714405)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3327763354764529756041187296088231473636641351245248835994790716929651003296852102,1829385139413144554586078457938377386317645394895419452127225511947505860203055966735038523613,2009122807885328968551752281799727373199583,15482503024420058229276092133276085623385911060622904222573376968939676789182977648864,281812644075321763057163908501019568353,181446923735903322568035853023434057954,542829093806449887855225059,552907652581279956697872530679636454743659280487650606332894108970114163793970491931289667926136203157624543995078892,281811183622982011441178769421579331821,4446973215697935447767163119941,1005715116232685631293989629354449124424784719025085541690302349644407159937656809625454465087110165670355,1412938141549583460465020463988700943373165721853307377,112331727600262824830384577683812154617649751484943572157865928514797815833818715267743663024539762440352834690798535660762225634743550435312306894678527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 224630908023303354578877911784788654193114916517968186985563378805676458295831844837545894924725842844395358022776200064944582630421254142109883532925895384577668469457952940925126753461453219867715282990941599175556864715722441249638046580181444984608414687729730667711678605110902465742074591810688220433889401495990208506098163360822437661654681650628232858646281564808859684843021305660289648574550144175546193954732889100658996083740420694500212002060559019368051268931832278735910918556061806949065109726758583917163842966894329449827457869856747309689598198028127106267549786633481691813602685581940916707681218232550030246210414493642089491003919227641854768095036147914333588009552615975717424129941444807281559581554400029508396300301795713591334936261993510841479101795043297512309308751408913819203027193705801009030927937726946423059523409392138013945587651813106162713435916523651177122898567309155257714076988133582398138357517707391001342372125341602255897768334240383866129476340023745632053019582823704651482588500919566031257590188283131539476245490071016321343353434748406877238273233125481539660908112879756370624287409514285941725760200984018583705329895897121485749861942951124928973986282516869196202164550546854690503009333589872117886548576556753985664991072399062930474135504569950368712483908844763987583486409913965625913375575579840143558913679924744570858039458424284849157499871150848294456436075395338533390260613357173050187987668501064334128295101537607114693876458266634131243189010291213626889266726227765832639514647625816589685604405205794220291113843373901261969041360256535570812787270724011552515178948466673103600628220736132878031900936242565509020094887056953668077944359852607347201196854804516719827773469829729509925774390907637045854863751762635279468959634960897700386217741467293460159234134597998561771758034660171179524170662105460536537085464413961522002537489316758170126788399454723436489642504878596714257442536727537922439264002587908717247254121180090622537723139628880508345600308209428231238068401682841046434462905030487380303648583294889596498940110622521265297843876721431099622401984750244140911806518299140663572727125049778753012186572736779965557326211267567256176963719156923253179486670538609962802693938911607453083440705163381293646075446920743583336240694053115852979481612349065058162008217952923315029351953367814223494459097902390095102865545054031051019382108418403574687413412237908312378239625094944830219167810776061182506873442261096577973515206152414768196635154199820180174568405115388011571837597390194107048937730113924445340632677683341494258369154078250592568512401021838954952287175794211581652388531747114543626032102581652526341323100392762675711576549)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3327632180615026129552426218346764128484714909020933195178856200000092452274055788,627198254804636719707657060182069551562593250333850668244345658397398931693799302728351554297568140831369,14986323062072480191169154727512072329447977746685034993528701435535699520350201897135612388027131,1829385139413144554588176642770732718929505093117002982450776325259175418979416198134118853383,14986323062072480191169154727431187551526439777995474073569263006584337296447204519214518122949575,9780483813697897611139832162373696852191306994653016400079297496856129733434517970075812534703338790674607083,5538268478394951596586139930438722065694677138647232894788376068990173792178975425741646106366166497301525215176145611775]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9554635857928777265285220678316137307449149082681308172951604251120861616964302471566294274262520065715976839886055867214657711886687851988767516020403375164080909100807674047233302737868272849063822828507860724356913276629462839594699311445854967644869899991533421507102280076983388229054473421690284543770256432649291245603847936619820784446747626464889330581666831921356072877410001279114528780057051320942457234919028088719826160912356075843586439835753022365864467615241240468108002686885238835289572083449511273037559672597802358509452221864718691873069623148238824572123197195418809892240194379061628539790410700044627796897842713655973396998282792758392043313518632683459731603292545172065379989498144648676516562696625002926812502508759209491914836617493838463420675527497780320195120881987389202699397514915931933570493492966532186222817975465554824058539269962343860845121625562403513533846633436461612850149907775103304531765681839142004795388567592394290794609759408745599194317465591554112892726571462213772910178599534383343948088626169602886368454921694901765943048642871248355387004055978859465180329974669635302016844210960143201660981953386379728879194813449036119829126758422170182943599865117701062960379762712032312307766285561620945965161642736600644234673024958380580077682735874635066411861588720974755727478917584686679895294516200122792341886969939598107169608058059504908338759717366549491035053295364440827160486499728252847355045422803154764800006306146560926367219514905189568273855054733455225646668908583199610660241048296246346600904425109307010956238730774884573838906824598495660227101885544976283666175830753695905702995224436441750786772045608836322886972229667773653361519096948717391736659937492725312260813107978661197003021335148260412457683448779437770344331267674363259871540206857083814286928016665491604079777347774453005817656795419219760304532393069292103417027139437482138769396407184276875453453855264139927044939281430148398660770399658081142923003383592102032527624968532484874749860284598151082268929772616611111326037540663983415803337472343737863374054811688735226395090014880595154164684793492694301393497089703396714038902400408639078773709459591289540110572265745695221165933943964324418857824260529507480062642920709807233585381233167766374498249793274389933901518295726323325962579399766542411848108261482813578186560878157427157103000700797994790747966851862517429959880127899019666232038470999467597280818702851779695348159861939146113449900347600647145346779231078039911850613799205189164549499551180866714158074119098937913840317492180122266480210807839780214646003781561906840109547038663274903801076411088185814785231476361607609775971469956466195099027136754005796260417253)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [223313615651018622385995905510055833290728197619069757339749208001400391789795262108642661,4446988934242293590981405945194,1595389806252153703421801825166832420255186735115382123,1829385139413144554590385295968103864813208418145409172873566951546524967867771958288474811785,122767958524502234121252853883998467990410140340438073841464936688262684531642515958508776207562157453,6053087308662706762766904179862903181581722472651964767292295138520473,225985959965216787201858580607022575002,41944805526716185043048721537019351,8238818232178327577777719823134575780217618414814269006310420474380049477977588902019077972538631625642192353,1829385139413144554586851507472148930682317619991445793554600953918580578465757150698509807091,83086567452888800942807197020423892469,1829385139413144554586851507472148930682317619991445793557924186355486583332757861711887838714,1219679016040707383843159243337280572009982,50420746497902932875489595521093578632941361518736435765915135]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4014594842046477294141610532821814839842247590160885490254677132951268602762612402704763357951821063086984480527468046016003689018064637019075442356966489478834277194316403042581850856247198336887618042481352884838866240973677109930227757970959054361654505844118408861464401444085941951221580204458013076249069246982591056359837588000624940258727164644570650552557648084969163890116118388668978962582582688063739567166652142593437293426303875758471962657629087851443411416509986914623840544089540389062427814328559646340604334560782096713269468732739588835349715327300517185451208610439942300335564756760048169775275490930247940009002063341776027111452691806632139127853977765302418028719069252579981059670856525674809308806482586620755800607815832274444740438676908542363776435289294143320771732501015379315213126747845996794672552286464355136842794796534202348804408142060105122967053271877131908171005569800891489208219648124041364706580597380410291345721140592645223838491229889103663369006651782017217843437802490613039856973261233375837963134338391775121489372053091206111547215214084259798900346076414506350710675868725892134941771702516047366410191976729570022112011353863436889100754537035680094867801013838527162454731875855108383248654549447944310479520833671058433775299038513887019400925627128205326928606307961879800010090121673298572733789251285108345592850864327978903332830367921426685446670110079725007981411419719158354924902557345376970335125847574417456195467790209614086483668129640379607323372867829323426262388794782891956638611445761930268003999021099359604606500546763623942455439754690764921804380379414284793816982476840861227343921882729388665710177469380364912960565941140497539048388103464338156029887933484252965841212610070566154222796401831136202769503700685335557425122450526119773282318634241778254953284582960133619305929639931902206170168353300312678468113394051737103301374377478928177701215262850154999488063127642469346364867842339648744906363423078417677581242519749907824149501247858687463309182355935233283984385608682717044295823905069000941370452655930395607698285210932677854202378163297575628607854631449757951122344220036777686390835140542856525544449809479474532702309290366593909804557562667703571155276882627006435779341450324742962071186514883164495535604820579898157139632095138081801277237664231693723077032075464270370561734680394327217333855610597104760070741672977333733355370436901976526009387156488274991639561733122273375785261314600861646042902331967452273503595570840184499793732077825606834367893574892561308559590303017411777679380220922951175873428582575161427930767994482596529491411643837749056575451281944688831718346475766268832206999545646822974976682846671790474538976522319368851066769024141035160303842881733990092862841406624927622994309286588)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3763488853013401896058120711710,3723874771756197669667310644767,26611551472500956390102677898505839,200602340649638467309850074452056441200032125431462,27259962848024734177978015809332987462247094435921600101927585463997487561922878484164,659898554128946274313992334729016035842987085545838491016168222405,1039013189845394366580570085423497315973607804708199966799977317526619550262182748879688150726,659898554128946274313992334736327195467996195880217908792735837895,1069691426925276478632840244936,895967623865973224976674957606595244368882540409087966529919964632544449600675172455034965579730694287049,609280296867214286023197521937521997512869613121580174638938474628957948497891811638480822946653630738122,109371047835201809689535517285961333541123356762836920060500936752393359311419162092557488077263711947,74375036238673618899316103752138915712020216445505392411979794265565604344417187539794457598716128973,74375036238673618899316103752138915712020216445505392411979794265565604344417187539704381208122207950,3763492480380742175149576859343,74375036238673618899316103752138915712020216445505392412604226032123255204662174159298651285671227088,5278669425574825219746456317649,4991224191936219431102034099712180203625427870691984790642183984160423516088977442046090215943226516333244114,7339766774710052659008921434868087805060193778673322272321374694197430944345024443442959835678490670816931539,7339766774710052659008921434868087804508013614555030870154841803142946553129420220125336444070968444011523796,7339766774710052659008921434868087805060193778673724104912154057183203369802319471713378138026240188776296149,4991224191936219431102034099712180203625427870691984790642183984160423516088977442046090215943230915453497046,7339766774710052658993006909148115069320913539091353946569622180812832215913044468261081761276889320426417879,74375036238673618899316103752138915712020216445505392411979794264234023569305160896869810863773691608,7339766774710052659008425629356575076687959070143547371049911749713145283876014794614771505268984108441251545,7339766774710052659008923316843402155654247844985209765670313921899286913982368141593444237987933579468975834,895967623865973224976614456708566293541010628679632232474647072446578741843234505999269553175505244630747,609280296867214286023197521937521997512869613121580174638938474623513430870595238740602878344474388442844,609280296867214286023197521937521997512869613121580174638938474623513430870595238739864972552727108366045,7339766774710519918403204045713399170537700085742489162664490379517025936517216723628084356463088411858808542,74375036238673618899316103752138915712020216445505392411979794264234023569305161634775602609174720223,609280296867214286023197521937521997512869613121580174644053819655153706636592530712974551347613099208416,4991224191936219431102034099712180203625427870691984790642183984115822025691916195763018779524043776221884129,4575717769086439512511479328482,895967623865973224976675209573800921476468656237919927821051111190926552624662439946398934047321481129699,3248500958310695756813893381861,7339766774710052659008425629356575076687891665337955415420418470297207243988767442901724252446367570116849382,220665883846968926750960758134775394023,45191318283739038639238790670102248,4991224191936219431102034099712180203625427870691984790642183984115822025691916195756973855151955866141437673,2069129481395296976457563914099343244439274,74559916190845624174721319445911153673253503836347764631908150811853593422519977787654019205473457797768310533867,4337865405509380031889015919277493108904028411805615882499773843294223511957589579248073702977350379764846744211745255149,529524585633469239166382202445492302297086354326924332429190162229630967125752311048583451732155168811837331903459054,41657524977319447509379147341180510025884494835439,529524585633469239166382198368436410209655461937100662121552915086091442889095723471659769162033612303088719283465968,5538208122276341421973871646645008112749100763353583749849260079390802121032097796740924394415708475247528015971745902321,1287211732447286754534100805216910468709013154256137971,128626952999588363778523494159233509417262179036917,270789598507585867114298741856839340140728165611127715080803373868985230800252596720727894946320342927299909858854017764715245302,4961176529021897974853795793129118347959532370913521175729147322937081,8367254149478884224850917393444438346098790787692018633983341826341365437685408980536623084260700726234459898,1508504949279214819342999847786554984586824536623382728699507345326645288788347326820203311403950771520550156792513412987961498251003,5120215518397971807012783369980,30173966169175108133114507979386065383189744502568413749050555907735826354563301256957,1604522732972379404910312231926406063919266147078844158,22124517204281469781004442167215627727972871935,33330803119041917684607735692024699583191759893204161945276173999826166040209204195072,3065359284055871379528296362861556567109854061060004359937,13045140875029374798484305082774357634208591039483286793986,70710767046009743987465754723535257753187118214314765572747024,18191468802523058632625271789268379920604857227968586671509468881050368110094080885492391993421586,1921986594145951935965295767297415696199447,3288119874385482509203531804440,139213606577682076026877718164925830325994923634458,397747368002151592428154652,25962752094399687247799226938994463,24345959485259700446894535058688341194155860999954193721793532225042282592884539797300,18724300361505191866678649171075459526616710393465975544208249999433335783612467288649224166059852,26936278010966315509361283783241549,37684225300501149057740609595572681781276047515587105469047427939482520923154625713021207181470964390717650672989871966105424,87771946927972053734782911802771542876507373693003885060593257057198787982208553263544938160894095242,5890275649404494349888238497785125855951438807141308303972159770756922533796532464723551263495266039654100887,561542323029404338984095582486071368999087269862281421596171372733913730038756447295407107405056848595644314811641755,8511596058176178463940782671662582780860143844389216922666341304520505303070507281164573085904818,30506011840787271275027462660730803,1039013189845394366580570085423497315973607804708199890575396276291279063119096078218026921908,159656241390565932190106977748267175658176095561885521222997677349841333969934434810572734,362783066816596992148996664356377006948235185301243532151283509669511472361409,1595471651815824086181754016966977393485680878293200841,159656241390565932190106977747262765757869810317009240202611391112593663542847489509011405,2341300877963919657615828588600906279727054,1307903929471619868932821967478186528202008524846568509527550259136669292700560251536049024981,191832215134979855995984583745021847604849799901146,609280296867214286023197521942950083087554635162222175332617654462430414669969372256108929926570231050205,2971918882477990777207198512990412772734571058583596173512923992588329717152886765,719027789233979656770962757755403364806595443699668250791260259794296991109444578372931442497375434813431,1307903929471619874360908121787253978529495001237012944090484293430533056813823817319211708411,1307903929471553172689421273349622551314685426978932247545659497902435917791772235026202210303]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8659337242934012572987488553695456800557653157099692035370432164737470799628192313222201563046887354185361470764571374828994481410128386146265463435731419001585900791635057622043652239349493922647255692658453744164117489021909546968978146205011162889296281209121995848101822401272328415296982846644729021549608367563993354800673022423726094014205441658659299156880779363178614301633036815758783951146389469069494626972916102970825739994743120002879983115027339302846593830926043194666261991091328445670111645714613868823851280105810815043669634723673330523839148340060230193244999255426116262973921238535337347347736184849744898535269466702131945189206624101054026358997458302024194388437191167760912076073363129774859728847926878739036114216613735542643588863824745809452596103760542103993302820950562786714476181527876086149342572128974292592502825005935849565524576048929961043244775347335908304387111080102214962015334830244897232869729001294937088238081480201861549605494400628934300255278564081682185425406184321970975000039289588834960367158687082074282088823107226676678722915853090932453613098540579717558079171076750717247106467110477620378049583607585027848329458504598716031821930699183021708819967549363270523681608364978439471317888842674856137894365263979569695922437647689864921791317795343070439344705614987473671492160244817113581817588293259574591780683220632148897264294377258998906354942445117627992543891484792538510466512942431858426263024933098364372533854236954961638245731233986878114112076967550008611362640304704327896249458790125910669356685384650047998701451282837949668933932016375619878929001801387310590683989842545024052660040070215578110139152552356515112417701492900276751382758634799575643007231853961570324784142775633088246760469771380974601493178950696641693512085872978568985630618912013937346117845913006242266408108668714076652845305489936273143807480657060951692661443246646811318649076069303831449658752611360608020835110872768159527898995380565525828414334725255358361679558945308674129786612715048477444991681490493657580962577219283220528144011955655583567862213642708375607403491079628882768147167604057574437607559834468284139456646096004777583506999475360147998598489515753985841708642401223911016188528954679870247438041951116627400279652499173343856624834689668582234741276377171716256548266514406385711121772433734079063446336979132407021691853044126102465962012702486987279353882521164433425201218003665001501028242584039618244640609794642153523422079672929220669088991256287035799443285015409240456546576360310955322824144205212104727300473131237315835580117917798610473535760494579953329763016710315855602471726953634471143386030358160050566963320180399751833691656112007542620664112784412922003258058873594715146391685130622570573367879559314879403934308448840102637704737501224453505564797320360557805623630891314224553370239114800187231958259559931849018834652175739273341501487771460947569594899523935839359777113198065968249403857714776359872913145990232213840076167169109761377972819251672217744208489578195214080343886881410131512768900404419822727462233331874676211768055660807027295036110363191730421727290417135538085862364028512)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [233962301564951795799709971500988641289,19489287279121817894300168182038911835677467079713042016920335825041870421102044491863,7339766774710052659008425629356575076687891665338959678138294377656755769095823366313459815618003950826008665,121319355060043456867103959883122723962839407636570,8632002709272927259836944890077361244167900002815660109916,573444380992369418655492754335485278188149964900056585200756682586198220877933302010234865560072117923933,571203541823821846835571384077120455694384751467915236353893295893346425519724376819996160366091486474334,573444380992369418655492769160492086817268003243054595550613958876395888138958779911269489923051392970847,573444380992369418655492769160491203353289110224129259594330384925170945100726766687038668073199997136992,69726994851540752787493453781109956326583735031156525087836852761393585230656646628557625153747529825,69726994851540752787530509963542989008717607986304266359472739467501855812099992730227282540696285282,8544987156873485723964762228044249000182089251789607772896612873675543409822220237029887931691107,8544987156873485723964761234084928691846266717390562864795431614735474980815453101376889929445477,8511596058176178463940782671770429151354780988183417662875857410500881739541610473414082861052006,1110983119115099470177266511051725519420601762524697320278002742700371195873714561751775432283348000682087,69726994908579253976602896170603152231739694245361744162479546385133998193847886157122915954864533608,69726994908579253976602896169609273791271359874746729118616706262767079036852147011704706267693035625,1039013189845394384674409406720233435448627963951785007265183446596077692890901285041581699178,8511596058176178463940782450833666214055287870887229024749984040044483196821618990769996868726891,69726994851540752787493453780999528385035086010557568994040420354154367487101920443675024766166741100,949721497678240526029628761746604168996390728029131542294271795591762472148549914930340748057755498164333,69726994851540752787530509058806863900636182219056989885302026956590882868228359987082307091294171246,28559851261621994870869425868550257,281815159004974888111431009471082803316,1552867664385319338328825347834186156435579588968025526134146604232948923551493829278379702892807034971326915098251360939917581594752,3683345479635633317030579587327400559471404358223683309065123478027103604317630645,233962301564937288689874595938543906998,28559851261625537006045940597928143,19974954502178250162030033658744791562338068789476076897233288927476596492403346616648,233962301564951795799764034488533233993,1916619174176656606045991485160230864564554,5138008103359584007845126637011513766400763906734904674257678537465356614374188859838040051021165653865378123,230705175079720333452215256256965441010539794432681942265629355107455761396044,1687921504706063451464285587576777693311309,69726994851540751573221622905153688532511108148813438856628671634211477710118565257219207048321937748,402582038136814802204471640,8511596051213470702906506166927246458446055928068929255848473255944188498461891029954098603602375,8511596051213470799245524412374321050857115455297268589769100497757137779290600924537822464029151,529502791084880025600696714894536574397588756491323292565949725179674154024951599811364633268790731638892491134054884,281811183622982011441178789212788634085,69726994851540751573221622905153688537448023604378867794721219827048517309860458206780615322557854205,184108057490871366667614716161816605183]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 61973002977433149112692702007867877015487357060686891108654126558273246200975258066731820424085432975046660468414083044239013555438277208239049223762825360924552003142947410708625097102145605206541556739106608410516856632433851982536443426360923279339028804647763508674437635534977722752832401786192164283708264908054383097712925629467890596443808810853103460608533658721811723966942471887729858394192634758032530221663402637874555057268695326292919725099322452609790383682842968079751538120430702132568750441242952397973051392074090348715999867072228355957701088817052377567072072514036096101072272612128310662127590257131936059342120522914505634764300861790752220667972430326744525467568290191146635607940644715205549141591226209205006509562618551294442212572199858825810357515835055927748674273785539572542819147880166779968057247753051714472546513240830212123855317339098895425906349573584724616747820068009366953200608733357771142571908332822720349031156137081513496132293476470567920942744169701367697795468175692684096267145110723335486766368498014593428081259357552501794804635862797491882238086422410023196245758334934442517762176567558309565919336745223587833890010667898843982812752056099711268583127198091745170883309897094061528401541896052683826910358287859247041043203171780367052734233045706543557275433847017702760360545728135654131575048776283827839869295146483636564168881518687973173653542598332787304673328332250077000392365229369976619312454923316527712912576274335358260545795198324306439767286633051309260216517287265141324074809903428786770619252838182620211912628865699102042770297723118826279234932602272738130129054816982114548451939713842658260693142142999978707678505385401514807711989990403142762327073900814189990381005997806263471734453833237530299202827908729058279182046454577134376963396956372363152385623379563935517561371125966737636738036692988448274427746577355227754374252560049226410751047628725360106678805179643190095613676751198718510326486906759502822498860828829490603556784588468718782587535746451625099586400862391691111610341131101956032492734423715852359577649171494474030601526314039199890139349885636037071976736965631899802805514068107210638920223289736499852130333757758801425250620973793706260064196701740851206414299406323671162249298157815286226324148810544117488463977463032097830912839383971377274836392912574638863200089044884538364674095053871630137203407639064840566748818592686630996410640392944863697283819143123804814485248721561469131369568324853495269848954606223377017487022728317280948813361729425545651790684404786068773004086435195316646989038888455892418247325998275565319079266301207134103218756108250145980316731514083903587233575045086225852005098330750282036065664722165314370299216537550947710875197884832086359261518519334354177911927357503108949117801257591502004760329808133814283492304347120588115320267649969117775300114913466041777951266984989989097517107027348734497930958062031930673905526)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [83086567452888799319421660939945423479,126832664776049117014229746755797693426777383408699055971388427271453015579604582347682429,35535793401932841019400216595367581734478226642544734620269103666764735075447573489386803488497056325992474757403635672527486,28559851256788653135949100611318426,1503459383199626780783127147792876880549410451908869652025443040050771001579868929601751331484,285804709201802601688288722337874260638,183527756738235691013565325658310166082691705555281939944512089849947632028792592065999519,1039013189845394366580570085423497315973607804708199890575396357737836173444950865654816289450,96520949827101614633587688801704832036221056933299168330790721655466378471214389076625494324673622704,69726994851540751573221622905153688537448023604378862679376177289759775658339476299922376647002665653,126832664776049117014229746755797693426777383408622831390347429626334780788237280728953569,69726994851540751573221622905153688532511108148840377254807911270686252729003943256534409372317627163,895967623865973224976675165109638654347049613586784284128163766643921108780857873529376174138454387569436,895967623865973224976674979842295874641136935873110190512895784525010709546217790609490162173626407826206,3496198981664596182971603923748,9780049302123488747345428129102937734573011444811505668702555425202698994513814908979592892795778873094681381,2824675684793820976892539113034827702640173592574067590379537900603165026898739466499090015865955686039276382820199674663,571203541823821836887831534839019016498774209367071643069449644357716735221298699392732036991306405360424,69726994851540751573221622905153688537448023604378862679376177289760505914216890588605018540785906473,571203541823821836887831534839019016458330997955079691113502211831931616585277729855854177695590921646890,571203541823821836887831534839019016458330997955079691113502211831931616585257922815225611611192535659307,571203541823821836887831534839019016458330997955079691113502211815595404273672391493417777752980085388076,571203541823821836887831534839019016498774209367071643069449644357716735140169060978125355295517400216365,8511596051213470651028030139789268619691297381445126019069756568435776887619844784173140844589870,8511596051213470651028030139789268619691297381445126019069756568760295441278271420879906271245103,8511596051213470651028030139789268619691297381445126019069756568192387972376024739085773829157680,8511596051213470651028030139789268619691297381445126019069756568435776887619844784173140844589873,1158017758700776317609770880676790845477423233178462652916262377361267836452024135476476731705838260040498,1200572908802154597610362284007591286761734497625920994079362170279579882004447193438713404077998795240243,1191613929833443380768132514885317509649247915636982395939762213875724714519726549657189894104912366777140,38332820804573171611935669726422989069820743188789274432887675793506896205973299244083643192573037568795697328949,146827716497110888894155240025410123417951189346088329921098921698542952677410887943478317884448551734,144640465772327876969782737798292502052598019915195117484673151092132999678211512020254804707425497911,143546840409936371007596486684733691369921435199748511266460265788928023178611824058643048118913971000,145734091134719382931968988911851312735274604630641723702886036395337976177811199981866561295937024825,141359589685153359083223984457616070004568265768855298830034495182518070179412448135419534941890917178,142453215047544865045410235571174880687244850484301905048247380485723046679012136097031291530402444091,145460684794121506441422426133461610064605458451780078725491732621013964262881552068730531026558890812,69726994851540751573221622905153688537448023604378862679376177289760019057158240434250506213211091773,571203541823821836887831534839019016458330997955030654250081008857877527034101629975011742278955290440510,314022468031063421844977006398857126452559025018826696092919717636053000577394494378669046309290479385297606456488767,656327998529500117551134697337743490429928323120298839556189118213579009637531866814814664881803382975618928542331712,656327998529500117551134697337743490429928323120298839556189118213579009637531866814814664881803382975634322241991489,1039013189845394366580570085423494704552160324883438234749726143597978191611929166179609981762,1193853674575621184978689957165885953927369561134217000574042410303058524786046410185111227260012823950147,314022468031063421844977006398857126452559025018826696092919717636053731328213159829965888874877919311321035228427076,69726994851540751573221622905153688537448023604378862679376177289760019027441632943715802222921102149,69726994851540751573221622905153688537448023604378862679376177289760343545995291370442585378941678406,69726994851540751573221622905153688532511108148840377254807911270686252808232105770708670575267656519,8511596051213470651028030139789268619691297381445126019069756568435776887619844694096750250668872,69726994851540751573221622905153688532511108148798472348576333969011486720564136854847385412692980553,1184894695606909968136460188043612176814882979145278402434442453899203357301325766403587717286926395487050,1039013189845394366580570085423494704552160324883438234749726143607879293336469009199970497355,1039013189845394366580570085423494704552160324883438234749726143578168732393619882602391515980,571203541823821836887831534839019016458330997955079691113502211826487098714295120386035512436093314249549,571203541823821836887831534839019016458330997955079691113502167224996701653048837314598967139373523514190,1200646455241372395353306112308592477061901238806793037567202325313338894190116569529084896668232399827792,8511596051213470651028030139789268619691297381445126019069756567786710063696238701709977345700689,143546840409936371007596486684733691369921435199748517843619183340405255388582098135909956996663718738,38332820804573171611935669726422989068915896608743493175405238969244394207895472512412566720782509361876057568083,126832664776049117014229746755797693426777383408622831390347429626334780680131098194326356,184143670566310402751831036106757200266946354568284024499451580240069004979046297966635273118916402482864116055789202586111947605,143546840409936371007596486684733691369921435199748516747626759813419250474667687908333582423750194006,4679299414620748487785115933401243782826647535247008444224421988063649865168685746895673933371969051782394711,8511596051213470651028030139789268619691297381445126019069756568192387972376024739085773829157720,38332820804573171611935669726422989068915896608748430291899708412426098290387849648171386411001460653970495222617,571203541823821836887831534839019016458330997955055171184848357610199212585387374044158757586449863914330,69726994851540751573221622905153688532511108148810445701275428834070738033611993137582389515325125467,49906512098193029174683468836513234401461660757527115663688543500084256036041755497393031627302354058508807287644,12683462038970249008587021950467139175158110261817509259795314590473665433437490077743432712958813,69726994851540751573221622905153688537448023604378866333219582496144949979928162589745469021166351198,5376638963953664962978895440590794673601972823001488161047460741471971996757523633384582544418273927307903777864287368031,17756431249282410454275198502619825447339533502414559722240352460066063282574078484271641573569376,8511596051213470651028030139789268619691297381446952985428304642604652211985219442564687907107681,655096685835862790075984617219918370305245881977069191651798435020375652474652592991158123754687276550452762774713186,1175935716638198751294230418921338399702396397156339849198020096467491429126982080859593396717842503676771,69726994851540751573221622905153688532511108148840377254807911270685847130329471794541141423256875876,8511596051213470651028030139789268619691297381450241364112293856284893438854402279113405539398501,8511596051213470651028030139789268619691297381450241364112293856284873631813773622952616559489894,200602162134785855818984475857304608685577465377639,571203541823821836887831534839019016458330997955079691113502211831931616585257922815225611611192267223912,1356792792903543782571799058227401652953704727564922165755059886501567827589679920642456138601,102285095786,696981374021346674534600306441713573475179,362783066816596992350035568370255956778724760528451554539233547618657911452527,285799435537612702230394084892914168688,5215428137016331144684049010273781218053102130124711767597030467861510938305423394964314490720205717037275229065540907903,23139743209830981442703680413981308540028302070366761700389174481741127900354473709560545409973908981244006311415992832603009,1039013189845394366580570085423494704552160324884062693741534200510991097477322038582486086530,1039013189845394366580570085423494704552160324884062693741534200510989888551502423953311380355,69726994851540751573221622905153863782037873755501146141439161362041909591461596266294382852657230724,8511596051213470651028030139789268619691297381446952985428299325367873214047953579886103870157702,44997404164303305083321460570770432514618328326669479685763975,1039013189845394384673967694954037834956331833291354401355206189335587689819890617008313709448,362783066708739108545996771137242633017237888806909056897673552639430025819022,661275194159388577924898720266985121871684444789805037181884730673268229661790767551234591552307410909879311794287588,893401806026869777025475977947797485357998221366417765729589687460709491824666284126934206166485009858691975652670245928903740048922760351893475352224314367]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 100895157757688016132647848635397677679569050710175418573026856559425959500184583817368192312716956311834062909178713761872355226109189336606670502352617869127528660877026966420386093687738837017148867728869920934364578382889810491478375920780478476893139586020978377823251873777437992898890135446031213431651622577670374048791714010687015690332755118464048960006931603342732699138923726817142999010459138230627536011475903473418129028387874269381887830349410665849745792675209399067787030939624575617427174791244386839463835829563791083768295648081882995251126971159393655950149340742328179582939549554969230458427697598032776337082053955201378413002725691465031699173789392359366276425833225803926949579819435988988468274669198195731805507426712165037576501060716702861500776998265501763124977786152941796169274506082805867328236153491231964762130008571277201579022983743924376088105849883002368123777887312913411259615147695891997137106061437947006344032137288623378408081374717225702408780422917810202946411672085006277735402217933876861262206182478103367942307583326922846961240664713765605994679134454071292617653848100491963515903520761199994177130361411333079780916758954096777401950609287764791004058623309539601677616928112123101539641836703362540271186863918188610313273327059818252751169852429071910538077038683574380969172540233811519189940727364287070860642544898251960797406940842956235494259585136269565271744776984005998314169754628695267354786559272322859261846085612081435590817448428176853269975257103071075125994872029671183554601184650500296656255889932209105450859313992746066728331179354797087133547309921341405022696736049686388026877081084060908784405065191989173971049319165457554878012626955209785884133724274459021586882898364817089009962425478578585561904489109022174608426116537054848306484832031775210750523043066925876128575456145402580515511406408441468508432797578184584328202444928233662415257748558310298312624618382560407616746214416157876603619485821839599764132778692061058504392620896109325925045206364859125379408779588098638325112516495733492455864848535460782756438048440501171865629603046610064251207113742482987409457038869128638428694949786729211436784706106247453714562232095307660338548766867353578755551874872546649305351517618421453330816433081425489816763501281933689331584396511217600928948027948242898219579036203842626256672242930106385970203132631681193010980059406170271365036821077940699446303981803959442551904036300236179245837816169960620864813051752245137860213489629181348442806379414302314718540218936214482858508341503319358852327972216011953754847003007239352325505488266485348466969568702628164246518488298585249296964544707580134428697641314265502662898831261750297882783016865646181322244688084376902283992335248832647540726882219385708235754202587653360952505381112995888747369070091787701960983076527372402605476427939507903629591886986750259173294770120242353467127203834694317910294909240360570731331550783234107965114923910394515510048641760286425826240689233875574529865722398722733543546711527410333192217246696544511612991938746783078328407930730743840252990358771893177230185435964448302955897302791601824311828781)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [109644454175806151564399187036240100959024302182426783884675245469939861222391854759907361172297462976,199442100303348863563063283143848314926824127099731658999656547676314575796643720587228494,1633829685685033890305191149326397276241993571417773537916635487072541130121290591163839002033,4679299414620748487785115933401243782826647535248012829601810119327194694761036013495063817648542915055695283,109644454175799686179970926896130623082402686980493877672594773910088952297795964276299494512851531229,60277676143722276709076009717699184022306899603608419019197947111035723796087945916124080394521483742850039526911]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 723477672658398904418905328721371454531398141697460469304095036231656555619617590764146175736756381161416873550734746988157637173079673194971983435369302476376438696224828857603840481509316927093901995679028307264726718329631515341969885528742761178726841126434331936982510851857171376740726066025430406316446715741458965460509138879276496577151338098294171948736964795546385796009937187062834932410158068883981525634311801705344463580926144372525534011267412724121768932385787325523295780748298243541398468370080044246588129528940414588852013228801754943090305239576623833793399175598266478771741526443236755212858439781802394978879102504774339870860401582749610597234635435888457817437711503243387705682423949322682405186915693915559750375651409668695564169413987257532824579604253244378490749703581598489428444801634810848729907279798146886438858457499741539406334530469548236760437762978657169674844804456770042038655129692590201285913613654503348032943294978741928951243738671022449368308352197356351841350293215828737496674871725261970313393067167283751226637702875189246390642126595777172356710841189442629137203618061931725353665096337531146835878181588243416493840906499112601106900447976435072043617246163694549762710746763144484743328616845752789137516039518976885401309907143521884938508621521507132038722816186248256462296232679079518107749650720634046527753061713301722724097299811946556248159943266759193799550103839088138654273341812068659962151017499447695166760711466777085082124122138091162849666612398169549193606134676093670263634276726936391936766094841637741353888484617931486519701305289406640426510413681400925669428744489315525256764536605624003848406827722465892426910393006870795120138439263092587413407598382867976387076670042908467775431308097574722040952861842458066353014863464057173156682624974472776696833188280178879709087582497306743605279453582327283229022928607534939925383569864274327171342337145149204687389271314405605347203435986255784782684464180726299226994983508522825392030784125481867092141226865662024412071617954283047978526015021464409555142546484806581380405224251678207668444182034854978705429340651939254937795093086869075660349988360268529614431285824760246998984417622467518559558282381962172181847716893497889011701524848765594038563640156580812770563995099365279575702831924493215159883680649005986614991369321994985808683762197620214624824937977610226665743075070212745261783658058144207429986401366150725440049266068148190184431728997673245729860696549853572920854365346496732351546917779877715297159117105579350150482398370794555201346500788361591360407990481978367062701092845906672213719277955074177135073232433048019247242492251328720435277590187843949853796828135097410836789601220061951540169331937793876636313226790831144)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [36997412993724048609442018233661151,24345959509686140571598822949097709102283484177343390820049866849389131134115065739030,38332820804573171611935669726422989068915896608758303118327325294318367229460335690262758259820463816564262680347,23594858167529844208449983543747379276386776861,9101173711790894859692167258639501450312753939063695586645860954348518489945101554673796110376652171003410217,1112348475743405452221794188392180255259987174640389854624789346402141445334974934444612368175,4679299415987880522963875163948034498514141727717590046669480916819933814621392887466452209204833576055584564,2703812179384918178371810539318,6752631129016594352019144547304182972721545659109374928668899437973412671117755141036907699597883740560406329,16588386674299060867803491488154319026186368373984936305249461466520423692195362111869730250930171,74648442579278458097675568426447792318645950176926019382800135886288581644237825968756683957252241407]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 48415783769980711575518594967623837538651738430887076395368097271566310298844427930610310179355252117729415137379038135354186919752518253700251403193721688674899937804454280575539057278864561552516011154147802870792978716095216607672996253242076019064281972187088304184319157657717220171751006499097165077317294705120141081189343210270700888714822280676781110548435760553821433675637680978083685892301215950328346318851277118462099884231223819695145692811172541965803583811064270597603459394618110755902221443158997530744975984544136911567129119682155904537731967496528745946111092650993001449870330472963214554843277594294996381357334725919147516980678973101982910496383074568422257268522367071396977434144516928748624924501388663625387912242033319001016025964980851694013343276642259319688170048474314007906544409705170353397657712609150476271112258165466779560414988759763230715080516340787640864034811328059949821211556268260490496212270788903418138953264734132956489127715458412355250271704420017089136042691027812286144425440397414277878473053919621872061265696810612468055609418965216750187201846556881662729112503875018419075677015728861191502284811482314727473772084650960869667403516865547128282406567894956972342847644271249660678208907133379701796753026096293359641754361872822245963461185156520937145174433595138889117204631683086508347997148075628448061856459664410819635650252585004703890616187547107272735264988116332966709044797322916714176279455264620125856875134106113350824771461179054214734382290406812082712656162998532798530282439052684559982640778992528896308050741986930284397112097678239479650897522037775244005130570025760878839696098128930362431729566278260926797731837498687619089764146211705176678318361987101389560028347726914133689973669665035716269993108073538222543497118190893303133449492043968256506134789202382780798611039004089618156103924138751507876171714342543705776898035030574186500171999551462648005986220979847421090884473095610624892845322352953996008658055584089469247619142534425167605125820494646992621803882471666214386070191974268157782699545495416085509827621946908693308730216209633926418985918237261931976966961442363821494955278214783967978144059558551226363129596528790739364539083989939791772025509196954418990243152312530049652512868294130183848754070522441975911789256658337229712409240448432733716728452742086770038583557118517998726969833821964602371932972118348717451594098705688071477946835924440510928107151731990472654496318977160710112406177832373240812738092442721773416182210347767236761818706308639604955678336688050067049946827864846308991339404994455600218960654626546261545757705078645534495488781967246270770466497533771054476348022913672834191503272063813491324466349976021277115699824964082061018372300279591999971298328529509267372853230162676424)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1247685749443247031138887073690285428761563259183279241994082510746679347745810740933623786537139232323750,69726994851540751573221622905153688537448023604378862679376177289759937897803218337034106433915959506,11748967710754850847539199954017960125019427033286474475781208045263322139020383062714185848830241,49906512098193029174683468836513234401461329446739227621232787885359215146156007590861110961513423722490808613168,8511596051213470651028030139789268619691297381445126019069756568435766984099530501130941651597617,571203541823821854294569901409594511185813334822676361090408159277740861873057618900465726088473842137395,69726994851540753698045379217533120224341515228152569924324247027701128610794302683968271087847979316,571203541823821854294569901409593959005649216531274194557517104793349646268834301277074118566247036729653,571203541823821854294569901409594511185813335224508951869771145050166319168085889318768073837991801502006,69726994851540751573221622905153863782037873755501146141439166806559536888034494882144776776495249719,571203541823821836887831534839020452102454261805065389190669654479337720434499685729844375597421510637880,571203541823821838380044181436858771905573752854350609337894774679012429893082437022391324487123451623737,8511596051213470651028030139789290012455795136169573503593646295621596526379507270362844989864250,571203541823821836887831534839020452102454261805065389190669609877847323373253396613483584322372198578491,8511596051213470910405930080265273464885218176298239212406431895709351450365931381829226111023420,9101552229746282055636267644747811960398500155311519734767900306375419989479233915669220575011359636592900413,571203541823821853798764389896866138951104805047775089627463674992080392863408790712135316581911466457406,64636571177350511180148902558327318419919190538796802786727608744422662586763505915699234216013644408089598867775,69726994851540753637544481188582292352429785772418514651432061061993371170127846918555866862398323008,69726994851540751573221622905153863782037873755501146141439161362041909591461597004200174597252954433,69726994851540751573221622905153863782037873755501146141439161362041909591461596266294382849972877634,571203542291081248577180746720959988692120403989566704206093478872733034065337804024986510686214884014403,8511596051213470651028030139789290012455795136169573503593647627202371638406150195009579932301636,69726994851540751573221622905153863782037873755501151256784193002317675588753569375873177735963720005,21073691100040983594231686616322227013607468958127661811227324588618709859469470730394350212962253726549413404450203291990342,21073691100040982951969191005548085620455031608705054536920589879308757578971436636972713563383624834230952883496644344133959,64636571177350511180144825502435230989026800715126495149480465204898425930175928992016664094457135659476978874696,69726994851540753698297346423210227810457344060113861055470805409804152598061794047936738678634821961,676029001627697357158409090890347829753789861266118085182765425654919520792362457227155566412199314453797563644623179,571203541823821853798764389896866138883699999455819460134184259054040505616057077664882493965373142055244,74556815046991010690598234182774662488475278947957473692279514733979175093326080949598280450671934773718887283022,8511596051213470651028030139789290012455795136169574128025414184853231883392769699203266887399759,571203541823821854294569901409594511185813335827012644740780129668726328460256464501978646025444861786448,4599946617810428735424270023608169904490209765257362465878315575634089352195184996747421328223184555578191382409581279569,571203541823821853798764389896866138883700000460082178010091618602565612671980489400445665601753851214162,69726994851540753698252882260943098391414692924470168168126258404360308793495377025176829811541260627,69726994851540753698067614918163392478736979250376552900144139493961074153412457139164864983561517396,21073691103735372888891862040421760994864629899114036353510504351970733187757886367485750749171536415106463472111938774874453,4679299414620748487785115933401255543623305312707095668249965809494870718746189800884271507826786442152098134,69726994851540751573221622905153863801785133695934664546768705174197479281392616482755663034490927447,126832664776049120658405760792216593671860918142283071566491730769052085228398622919473580,69726994851540751573221622905153688532511108148813438856628687965770923373223218320268743429444450734,6699966395447558589324241930298821038752458048026723069808110090860975,16588313339013162752967230700353175462218061790453059294518219491957727492793658936882960611260893,49906512098193029174683468836513234401461660757527115663688543500084256036041755497402935147616637100708000283103,54886124711512024835461200075631120261046845524603222038669448695011097062,4679299414620748487785115933401255543623305312707095668249965809494870720075823524095467852649388364349422056,3683345480629484777796348667527118667708136098985751070911232839013583177793419758,281815889340080464324028177186423060975,4679299414620748487785115933401255543623305312707095668249964713190100646033987787602974841554668577899002352,670513571998710104034163853632656226759287317595273715,1113222863857277271901025520100158285288907307925036292861537239418743543963533827121987408179988799797753,8511596051213470895584542657821395645879596430005432060913785521850190400701873635014515772996090,74707121772288535850296943586254039980720042408142716897076681542160466669283340484956456081114778366627964631551]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 10381911108032067153425714036955992984793568383073759945397330716680246636984198269212842262875590362087223115675302605938898527403794273972239313521359932069338655560303039392863277299947109165537747039061652875643000449907834778611341679701772658774221271970256599161678021434977481397697367647986270670427657943248058961444259451456761297596581553718348275162303837347925991462883725147122773784142651663941219721976027713554646703510283366575314572696424980092691798200330427574159370071206106451386454109687694424036886447795022691807550425525589018644171621983995996537575563578703621202789350853295363739581467132688353018429602139741908740428917446220049476174650996857779861650373571445637805339567179325862001997621723488720843256727203397658210301982981353331498074492111660557987381106102265422273551226874272178179954826130934792879771397758764636880277977267473334666492313726761383130654434053975600857225717858863108201045173311082591614694296853889537575516172295816089563679434630413884852153258475216121302468479430848674426095244122829736564822891577075993068476951855620237279099046107303959590531862478386716075898361619435471766947098948215071232689537396223146919013504419633279521520317289895731532545049850587684683360610053511667196420705234484792709941721547085359474791784937784660472547794094526002023444110996815478804744604786246460740667648752755994072194946342158583102528693848275872909873662094530353639962675618751055368115375932201043217466078426798077163079460133864392507107695775124787794575529028786629151218934497327079520174807305218513735277325153208930147216083856738096600511379138571847815049398986982315694245193722295894151611428558837772292541809973580161485798255556476527384332417580605701323673468358150580655283931317983188350200140160126268226549691094690968830988210497125585025126011666808149425718006457123936652412057196688568253114225316746131868908777082602949571700888465026880287361544596818514130078369427487849286068772732472847769234909866574496351490304910100007824593808407011390992806396262749223924096371374023993160211658283990980710034327004038806563941498717096679771318196303779643051466737030133575150548268692307854417360104806180838081237846709017394255121148564906257638191554168283309055395624915822249162232596874931155417294037212322602779450619029896942960955025892698300516668878715874749470092587017533668528613593577543979812782116091209623255690860346555908051934293775666012941602431890078439372146186575554341525604027530978152546743506339234522458174805498319200834973171509848228534733712668484361155433819835976800795204077866760710289604244748021564971295097958620065880784160985263844748650792667166532257966003201456514504345988045365001326166051800280214114364678554236908372736848922754603342613935921195929999759994297329657163016741982601151738776031291679240814933441618030666933488000898188617507295666784238732983215930579533423775691464620136483826679512378301133337512819812114005048622752597623730848091862043998957131109517590161630692445)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3288119874385482498208415922816,2024940593141255218867849244025677689778595340884249158458212985999646377849998618535015857105,670513572756935440783799372440921282776309748688075731,1039013189845394366580570085423494704552160324884062666517613996128514941113856416395754060761,9119792710926578036088546751105150454258421914127615142693170232690561516950671749148814244348946705719344114,33818263750782848702173775041327925638899921745824854135848834962854134177085013638131,377088227090642163459092116464389585080874428876276122594715274371305404184586159000015978444163071577534003514079150470254935039]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 93648464953431652427205569794979733914080150799367876219840631506277994970902731728982493503351162477836281296299005729930398830041152279744418705729279864871210440371522840564599569619937613962599909772462024787933063815334790708628095964997213347025179189774155872349081234609766523724971895455810618975864675344086855103017136435295961758382106758466652868961013499717856336328918561576801798638038474068470622886006241472547853894058895637326036241006811032566351880750653875675290576349814461807534491171550451846308460358825559763558416707539407691473974341153016317110583628974464151830449212370608705843430918629406609213804135936075584510189836746590128907793588575990041834632399661555229385438389193656230087363239878134823372962002726094433649469664929235656217260737969395794226628827184466270940837658960328293679009656726265587961651115643530333994046746477388486308481682119796443843750464211662169877279161845200252991426272084765145188834385734312509972826507120483493026331014389944807860465887533656754826315763162770610262933162727764162299481667531568650672177902998332411229277934916952288946562659800168353994378371707552828927932969426638284545595164761038285201483185582034076529800831383491499693452683096610703646450518516570570745988411613264171908341046135820172433227213860528857981927339707354883209007880138023781543946229718963714969030413378895988657104182928103249332829993482282225463432550811811077286340055227890026426771720041946864371139308415628483527382777628693500878991266667417252753151115811007565412385970867672379714727695407091439248204451284967001446406712691982089821560469073237965488673247009505685163721899305587241239030543844038067496292395206992782897514564534011077495782677522703701792545521329055131366417174526451209133435265860796334495842030357772988371018107905004107679546994551668959267052712388583355205446068570504105666308350275597882823317983853601958865191487332633365978820419822049177180595679412890227842348329522668784565577750214244161135224505782139636238094261493912187101294887794833204815531596900500907207628120170318060504238194047110548727894185735613975034789949280994268645931329554520230735566701768654584443497556346055460654916618273850009083337643013480782917638302718344780545869366019789798627496990419329471770182700158174520514213916403372165638264291688026803242143364300972304971047772959172058295504532758102689944819570628364005174879301652233688984263081481003433901065739242506351936425610893288633523985078369372437998336633611104775522927637481393483055014235321753214543899648998235489156042317585650368308525729601924414572086992646804897500486003371790861804806305999492175711639860655517820469049846679665705450242981913268191994731499713142201991392580635886545794310166703593758100)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [69726994851540752787530509963211651241139655294127559353387175163481857343193717371514870549947989080,1039013189845394366580570085423494704552160324884062666517614158506636432688359498149481528548,573444380992426461632773309338161977834112216490553544786070935484689144502836258919926169244990217239784,4697656369089490277625796400623397416386014563697498749271648772395911768592039270023534550405174858996628714,4516296646315189452987548876013,69726994851540751633959681227806410313962289860656149525901526201869115169675744564590693534847319278,128983095350493317943826121997978807315475684506865,233962301257902770176578692055728700658,571203541823821836887831534839019016458330997954957085476614056925192398124191992713746347826783249874234,469168469096626341292809256862061324855799561585587967883434503864060157916883170475661059587645280562074229965700417,25802961161667217696577544298228670432697706843077482973107166588200161984623192325503,211377857977196408065998372884196433801356683438608795124495541089156017480883171502439916,571203542291126069338057037806562150447729352090232510021784040091514652135948720105673520537452331253229,573444380992426462627966217116269606124032989637100847694506214254309605124109188482635824072943019867630,69726994908583730371649803462170600515401055751215657094023152779998026425237162535037471105954725359,70000534789114558304781898115439727290093025962684289316012888859279651858256852955709990106323598832,949721497678297564530332189130979317730278291780235777147791688110017160126197247386956270380912344153585,949721497678297570001070085316755383756942974655476313135909636692807269054265759593615336867416068177394,70000534789114558304781898116212749847465066701959792090240518918911874083746377555303378577604591091,70000534789114558061948286587886161074452181733338162548490628421197518163108658847642556781157268980,64636571177354339135993068141936614047055756912335357338311097551756165491851892312091097589727874269906586418677,69726994908581740775139889777157472265595896311150967608148622330427768354732842860195620630871260662,573444380992426462627966180060084633248695236836671923963077260422236994845425986434281854606641712971255,69726994908583730068085541590473557073922036008510664528369861751264283843458940817803349047055072760,69726994908581740775139903350076893499194813711024930518079392551049086352540685497001595092213022201,571203542291117919204555189961199694450504163660322113212687143928559375509682661036903721007294057659898,69726994908583730371649803460514167912197986866911418353569123161594423453344058491512224740437769723,4679299418448704474562118293947891461612115411767716547270133660731800087950520286619445945837064673143406076,8511596058176178463953449419395468165914508684646433329102756905034893027839997468358546475302397,69726994908580248805430673989487630543611808344472637917220166397600732583554057314348865785914572286,571203542291101620429946080820469231984062043956087655108439661208517625993836251962491635673446754663935]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 63139746611777485092048779059023659909226684695116636085270375302530610334283737678846353954269779529836852959334863046464111592796660773466855425057627190805321004092647813634438141065770157524941624310375010931201183635076239557472166855769359318592775035961208327627380156732740216521740543954084101641635118988473446125177097333246705352650826441491809756507096105890230738904248944840841702113834864381443339952456414869129336054826359917497438978820277361482794465154952122926025959667792057022184725536337781345932559087370153699239600025492483204819619880698757307894992343200212797936161997515014795278592681781207055902799131810305776569084730045415592327498536718626063540823643080739817552522069170924049497736279209421758790297623560706318885867960435002886640156113220983931779880059442286561861792274956444113577408174753058091512611212597910977658283509902852149414528836363970424547390972192742545565646182771332223057339799872055979054751925297199863864314105036823259786140081174941215184865048189095679103468222632549311607452476947150206484949352884520845294146156716801923748205021424606147483399590883635404807660034068568458384589412530629610225468342382550453661831028475256943002152513861937003172394544584097060033820171393466357596974290162889026050536750797630214955948642187213760071623902015724476684078021672294024175480412336116177537938395558816490083042056899512870243568548665053874951972861925440778515015737963431665795473126500616779129227877576803609680982828532478016770148770566128844508054366686232647837304946306462762115342827955572042245813534094954585368042677745733991108966356661265193757184692580184124938911749034627191464480875664748775253250163092115225112031503614457745926060404860461442148247595203038732907332299850953357668015798683572055491920519382644141186579290667991417384015493807854586148314194819253235184881237327950167731182001546675944480137047460767708237841493375203995761075500265455742103063160483173357268560457668401396195558897034001867702624769987994179781724765448826456853718027540892807153108832175359375861152324846303531612394949397270022170931889183074223002747624629477240863080948511552162637773633240124360003820856977704298975208886080769274629012302426752717597017797797625217161824667163212171604846073777877596768379862702863149115635138644673790288967102960524978676614838889097009722657044480182853822299294734833776521389094390500897933867242777125026725080069704266004630866763746831060914482146768825748491239204695258980510451690964232495632218372068565653584411069910585728426989088955371031753249169496528803950399290936827717769413073293178688309955216064286146038332256755720025037911579386956244963839483816697238894489504246820215048138730123824685145051890986425136958125793689630272954611008571295746931954365555312321368808008338889556818451631704251334465486986197645006638583985508787367839577)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4679299415987880522963875528331853324338535541755142907298731664118770769020149676671275963244255165093625344,571203542157582058832184582384846897210821331929807828652129511521492967375423226410084119404292597726793,31402730989594918921767731183193043829429303944368157409668544503691018239993856140430020471491856536834572210154980480499310,314022468031063421844977006398857126452559025018867140951242411314598251171990713326102139777151568296158668494323315,126832664776049119995838111500322470078124355363688628131185259531130032551680952368217736,62722208737238316793481,3550907604837530374198733838510540185119051730317741242476038399617269690091030204088935190049044564803526684944556473995,1434200160004254253849999994396831653534290821292409206590099789642734917306345868656495410829,55319334145256929622512281743867695117206012543817063664595047977576456324112661654885201119647660449798320930490,64636571177353518750085049697233443827855102632273656353784603680048948668563932391390081005449295976100821843665,69726994908583730068085541591357007572842725768385123396393924218135723812503191602279337905916854150,1039013189845394366580570085423497516988000868668069327285087609092510721507653072155182219143,8511596051213470917816623791386105167406092807205884153184367839277250798258775545267965332144009,571203541823821837882720945027072129750181629872110799047923839409494713737477006209162007365748722352011,561542323029446897961985918713802863373497118295605960007100955413463209477408854362511125632442786364545598360764311,4660587537260949020596421623881503306821596630709510491177589234840979325922990880006777429789219438060684944152350277604,126832664776049117787279280527342058099002479435040483346830388412427818507380617258319864,1039013190695378752028588674524767309433180188523488723616767549606021942054686334974955732985,12721091906643131245332516657011460697357604599656258493811113577689527733822867815124634440643663516682356368954348467904902531209347068,69726994908579253976662186243089833165283001666048115874129920704966230912950001371383855865388974077,379773929746221412131907280316581406069024844148113670800518701603430371379799179835503176905395323474861187694824144329894903807]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 84669088959746397315231662475207283851988042877752393640674100725147246542936148024029747719667581025550163857401775038900605337652083981077921250633718998240550907172315151096674958183238496694624862488380470477571134754342524435693085987895466184538773322020471258618694576451855631650078637134576160801297902596109636049701940821186038343829885332300694479494169716219265354853811576069238638556376778008641585467972625378039486250560831560795066034879483431081156106880245928456545871754940348808879569633950814227771075592809249039264682784876645805014636874664927324875310568237811280609891677022985606142594645854933312120621198834027452928424563734126324783506252210782887771041587213402960789253627329688047349378651145780187015962317301609242963514531189662584937292253806530387216757751365306786253644868748920808383590026954958256868741777639374089428797172910247990037066580766298512580980608382294674036127686208526915085976270991327455425181807411698100516806591501238585972277306528478758267858191292703623008173729954052490575223329301412528140708053127140418620063506092865803994649095619760538993499411568951031068799062800944808902705155750347675255793159044065441579469661083895609530100082679138823215227098381710096445744981645665595035375220392528460695599054656642012007326802459355116636911394016642414790746560036147013916659550672635848653624440817744140405835420416763239177972511821103312455658420470967325333122695300943191841211873318041878843940890962972945617248264015489224678230485215159410181765158543690964638959075984883982371195831715214503760117921431605543203543385691582044764517626785597421366846921032251836683813434335083763429032534251199745857321714229310092419511717418007961427007069924972909519737757587769787634151179630066655716149160498101388467924387032238500719198952617792360743792807844605439125989037950014419427276295498628187825244941768013859733843588987084370723827253710235754624379599594123293714394355497249380262643006171535032389657195957590055241777689362375998601696289463008723012778905697315986600469735199990931942224378777627774054370310513359167709771373078945896026604773689833252999115902178761534446000462916373353854929371784311844127864135028842340922115990395675103003795022125965884709470298142548034733375902194124653685199915344410761788598754159758039986550748992474850890274281926588619677513583097091513853950188590576171799657622081663544667193437119988290849453011800150613180476904349596374875622529585795624597430756895702094215625517881034547712402959215484716392995325707535956636097211016155042859863733766872420281341280812088672594106619688487246952019680169654942361944921771401408538725628613250255715239362396278941839488129785376239132762365649705178927514968913401518374284860929824208200404085678589247387888746727691873821688593524141058210416467716938645794247520663761410569174875721232975233934894064627791869951678675602675962883821722834)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [18824324462786328815595410224693256,571203542291081248577180939400806172813688608963660009561794336891015758075888012824136029603897255510170,50469007049564657450273745877737052536925606153858495709280310460731900310,8511596051213470658442343899878712196528599836505877627673526147689100972860808662658764861718935,126832664879801548479835519365748806965816113037436619148090651150453623400013020434383280,69726994908579253976662169958943806700600952744374350196309301369406745809006545464213233750927065521,6917763029367879500855123651765933232458898338329490948883681441802791327229008002918167052837566871297442227,2572472058561446885851057377981171996443436266981693890809387738277674395736031439648493040422796944108751149434889421236,69726994851540752787419335986170438048621489809795223922013061946894909649258426830825595854869610939,197996503455966170937621636667235803272251002060958754431188363857380505669246179647948014345170726001022165050068318031200068060054410084863]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1316751128893948285110494292407480653793771239033767600293499159665511450337292448694373196290373641475110729815791972136774131706546320912570774064794578644872619910770022491919155752867648873059548500078706468429173437059484704322595298263675705764965474048826220378376737622584899724132379401301499609858263352876165974237748145459877995670026838700504924685118355662181628412959330629983150062349944163722283799329603655555738552720433579841746491017680329261570528736559617180459384367581531898391071128466138922913789118114348952981319093900890489855272222752813507798091576253472149848778406681367820185148692830650878138307576199281833651745113712560890906664119470414789041067647690631368697461298065198341278923623445171648189833646684238590973164155118844214990026722818408432513340794532395906024854083793781009941917736850712319208851526279061962655552252677262074914380095422509226547709647503493140806523839877225599471879727668720083079675544957176925118235707322881541563550253521769656511710476408164280866501440140188528524509273903285888294251327797948356397069085097501830084668499345329588539941644337844521360170665397824666002049503190347921312163867973942771066131442029821902932380074063383452856728470907455465873401948414729808525173252683908246083494872619239838594795069355734632161776376427643395976574419065208471011257060121467464621508908961086489723110761557714754329651987634858047694795235676568227606372317295881380392970030477399894068931618346505032909469656556802501138654542198579445132163944205875984412795489042409636410039267988655703508711394743572260470426270585347945286055101229822764956178988252139504035841797278212426232634043422931976671834205802955641242413566281693729105396746762746314169167935647574518516507356709345155039015746727395243235535406573177988459702375878383855032260108104634400047591907205627019356537606613465700149713254460462663787413983176788743525296408961192503675065986745435951225488044280242220177674870245361660599868228238973015096066825465233815690403106206668211991816603547762955390026722760169600596103008513702599683256848632965678949148354656638764046038983165284099866507503961946489103713656449488162243524957711333597979603342400668260098826004534901056000895710193691968818925282261754496185222198008865647121360264678726678258177441749082459014909799895523001518320847010132196931076458091296646812468103491257659704716521820568060135806066776955980218284800310358695403803838454835017776912284457092151120994701954613506916058064715519597579387585518969061381893051618842664873855090494618175256352520639494999188932930138057847871352304784795898616245030746825160889909572855638300806116333595467856133128270593626584301254229446702399558671118827063002923902947200285179378668045941712759465069154177656)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1039013189845394366580570085423494704552160324884062726408641424921079962445721538224227205740,28640000446691407926737212919956092,115652978036546043110940516345319965310,15578128661938108499887153810424448,15482503024420058229276092133276085623385911060631544366884483913841179264246354133778,69726994851540751694668084109750015838644214006844679439918651690004549917654619713956151610505806613,4679299415987880522963874071122672064932949425572833874418060070212830330692167134615898727271610719932629792,824322586071259051099772495155483471765832805252893350151419787718586789350522942022290187008439677469553,126832664776049118008135163624640099338821034315126827101913606181277476971195991119217534,15482503024420058350602436965898449621205403689929845925935775819508907401282844738461,175073261719269318096923827439814211800983950991727019443265774362430946897056486775702430,38332820804573171611935669726422989068915896608748430291899708418273532114630744643067976551580015111007312659359,314022468232909232775818882829270548587420996091984173814418551801053576326807536746100159872303125162791700434895791,1039013189845394384673525929253140363556765565202743775043971816542243780427354306805607023536,15482503024420058229276092133276085623385911060622904222454529889465001824275962905521,571203541823821846337823077673182062753801813179855318375911328782301840181008668701023093034986833560500,15482503024420058229276092133276085623385911060622904222454520218058444907242565256118,69726994851540752726710933104116404582388305221560258454813257558576665282010283040500179322666075068,69726994851540752787419335986170438071659758864871149662307380804431947124373829770410039243622695885,949721497678260897882758109094067102907162810427427590795024311884846736912263839303464450729046932833249,4287252296635750401723273134034487427729402214411401282072534715170284111943655335723347565806287355084422818585016124415]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 414053778131890152206698564910023638406376851395694603639748749015166907869359072349291537707295124833224072179871584136458417908236720194795061318448338524304540852526801437149578160316239534091649030624679125638149467641399781438969986510893731902754754058656381370420392180948145258432365876483153855567271770976327834709572447112906521503060374116813716238010391550812997148174172613356418727587647105789122825756755521268419034143944592896013542460601806803452300638475942354168870461822743950028666271700572416144626657371672546629516340461150330852423495153706474180849382811842655759256134344231411956836941030687795179767909811023376370696670457726067544190408063580259903251492671748968653317920462828500469243879526028575806454795478885821653413420096888515473872891701835778281861669288882523481665759408088840465830022000599775327105512952348477718033676752066819557688620468109922001765921751002553053998277584130249988363096411121446145558680332492471350545944840700793316799039598482268570211003592085821491608217083374540333822967464231208193715043082411326724834794505924655163153025852959596479106476199362223784798376463616871278561012435882003711614946121221891020447303980278585397220603396711210089097555746039146023264845064507710636071803202584687086180715524184224324674837869274168119511408914521154135875569594591041767730343934561502956125383915552495122824861382058693054104209723397780447457742584481320646520237825113536891694595429715641991121811070819202195283564456014040155424017982710523803916536601400882680648067324799011063983923397656049347204883737468180835037955065868314186474643362158775229482567674341363723606997748554921610491951241073505439247195493549107449329955811603844632282456392904131369754644901477350517410907691408643879096923032182633970943667428267875827120759216191612311595775550881733564766395641989908481728718277549308701817929589419657135624174100974022770502278205789056541779675054934963392795765622610664122135376149798258245402393376987991933368334567898275588624058153926715941356809451417646964239040668269562773890655861337775263986892911722298371611049823823618430496212072808485379619443415961771980599691507871995893018979297277863741432836465608418997117489268602504729507875139226146221970069382207514353193317759875190554796953998572989253441166886223523055943486941766222205040215554535453845983660971964478219106132260718604409741289670771535611185760552588040518653973528822378352060192605141142588294022825330784054618329801981597664558306708353464721491355811274479094746811008048437461274389332969060492123666896441895531401764870003054370214682187938958157862478243496206525803762077736033542886095568098702040478789097644708681886372043230767152948859265719334851160619216317193436068665567711803932958423935828000145061627972828117668919112954461137353221162915961735502814980742988346076031869883869892594524942412400974838358651817610546424134836550137043435968175732232727458127214808738984472067215574129516900321892081759988335726342192065891999306227004)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1889953982473151639315929215487803420823475471267444363092589848486810137296749705]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 138 s26 17408 (Replay.Compact.unpack 138 17408 412028089890058209244055559598992507248478034367597616526675003123428999759265641376402812550301463686220023083254501142532279778465500056803686089546700250618449117701104120749397770492736742724310165819549003015370308349754779489568637274434571689690495916707813113275728038001512114187673103605805631015917257085232713941156226979476050600581713461993318663533552152459960452971993109344704201126201463846753209697735070719583253593987334640525661381167426523339274526337096912628054022094274292148323940602956879049956929568064702134880404766139047263520960542995661426577234547552478189313137707717276366865989416093096581440814783536689649231581892350118747177917681149789218368520254316823753929533283939174861319985168020913768620483616132074377093)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823127856658830219078120856528929487656881906364317000007688 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17545
  rw [show get s27 17545 = 61514547649963748823127856658830219078120856528929487656881906364317000007688 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823127856658830219078120856528929487656881906364317000007688)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823127856658830219078120856528929487656881906364317000007688 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823127856658830219078120856528929487656881906364317000007688 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
    exact eq.mpr (j4.mpr trivial)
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
    exact eq.mpr (j8.mpr trivial)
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
