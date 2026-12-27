import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 21441483431939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 663578176264681548157429039108) (leaf 4243725))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 4342037)))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85214097530891) (leaf 85218258296859))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (leaf 18144022454287))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 708149458509379421723259224078) (leaf 4260127))))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 31339772715047)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (.fork (leaf 4374825) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4358443))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (.fork (leaf 96214716899367) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 34638307680295) (.fork (leaf 34638307581975) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 35738356228151) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 48933972287557) (leaf 51132995575877)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 52232641437767) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4276553)) (.fork (leaf 4342089) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4309323) (leaf 822053845287203943693542785036)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (.fork (leaf 4309325) (leaf 4391245)) (.fork (leaf 61029271330891) (leaf 61028197556239))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 4227409) (leaf 4260177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 4391249) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4391251)) (.fork (leaf 51132995624981) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348761) (leaf 48934106505241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4227421) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332689936415)))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (leaf 4358501))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4309359) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555347) (leaf 67627952005219)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 68727329415253)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 66528440377399) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65428660084791) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501762104)) (.fork (leaf 4227449) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 137997098901619) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964552795) (leaf 70926889607261))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4358529)) (.fork (leaf 4391297) (leaf 89619124215811))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4505989) (.fork (leaf 78624276406403) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 88520417992845) (leaf 88520417992841))) (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4424093) (leaf 4489629))) (.fork (.fork (leaf 4571549) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 106113677910161)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4555175) (leaf 4571559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 105015105904783)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4571567) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473267) (leaf 134702591025317)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 136902151184565)) (.fork (leaf 105015911276699) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 139101174472877)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (leaf 106115691307167))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262704726078)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4555199) (leaf 106115691389089)) (.fork (leaf 106115557171361) (leaf 106115288670369))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (leaf 4473285))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 122609976598727)) (.fork (leaf 4587975) (leaf 114912455614661))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119310502125705) (.fork (leaf 128107668906181) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4587979) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4506061)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (.fork (leaf 131406606491847) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (leaf 4407759))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 135804116164695) (.fork (leaf 135804116066391) (leaf 1163730740281207899548793618518)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 139103053766861))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 123710025212065) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (leaf 131407277777123))) (.fork (.fork (leaf 135805726941411) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 136904835915977) (leaf 136904835899593)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 131407411798191))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886)) (.fork (leaf 4506095) (leaf 4530727))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 135805995344051) (.fork (leaf 136905641320661) (leaf 139104933028053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 136905775538391))) (.fork (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 4456961) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 98416021889041)) (.fork (leaf 99515533533201) (leaf 137998441078801))) (.fork (.fork (leaf 117110135758901) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 11677319179) (leaf 12885426187)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 14227767307)) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (.fork (leaf 16643981323) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 17046855806))) (.fork (.fork (leaf 12080930868) (leaf 13422362659)) (.fork (leaf 13825761358) (.fork (leaf 15033172003) (leaf 16643981347)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 4 0 62 0 (by decide)),⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 13422362691) (.fork (leaf 16643981379) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 139651667968076)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 139651802185806))) (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 136354475212896) (leaf 139653010145376))) (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (.fork (leaf 2236427) (leaf 2301963)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2302091) (leaf 2433035)) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3743755) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 24764350480) (leaf 30669930512))) (.fork (.fork (leaf 32280543248) (leaf 2236451)) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285155)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3792931) (.fork (leaf 3940515) (leaf 4137123))))) (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 24764596270) (leaf 30670176302)) (.fork (leaf 32280789038) (.fork (leaf 33891401774) (leaf 34159837230)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 38 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 19932807220) (leaf 22482944052))) (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 34159886388))))) (.fork (.fork (.fork (leaf 18859163712) (leaf 24764743744)) (.fork (leaf 25301614656) (leaf 32280936512))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2482243) (leaf 2531395)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 2728003) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 24764809288)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 28925558856)) (.fork (leaf 32281002056) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 19933020238)) (.fork (leaf 24764858446) (.fork (leaf 28925608014) (leaf 34160099406))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 24764907604) (leaf 28925657172)) (.fork (leaf 32281100372) (.fork (leaf 34160148564) (leaf 19933085782)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 30670504022)) (.fork (leaf 32281116758) (leaf 33891729494))) (.fork (.fork (leaf 34160164950) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22483501176) (leaf 24765202552)) (.fork (leaf 26912686200) (leaf 28791734392))) (.fork (.fork (leaf 28925952120) (leaf 30670782584)) (.fork (leaf 32281395320) (.fork (leaf 34160443512) (leaf 18859655292)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 24765235324)) (.fork (leaf 26912718972) (leaf 30670815356))) (.fork (.fork (leaf 32281428092) (leaf 17517494398)) (.fork (leaf 18322800766) (.fork (leaf 18859671678) (leaf 19933413502))))) (.fork (.fork (.fork (leaf 20201848958) (leaf 20336066686)) (.fork (leaf 20738719870) (leaf 20872937598))) (.fork (.fork (leaf 21544026238) (leaf 22080897150)) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 62 0 1 0 (by decide))⟩,⟨(endpointC h 62 0 7 0 (by decide)),⟨(endpointC h 62 0 11 0 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 22 0 (by decide))⟩,⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 31 0 (by decide)),(endpointC h 62 0 35 0 (by decide))⟩,⟨(endpointC h 62 0 37 0 (by decide)),⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25302122622))) (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 28926001278) (.fork (leaf 29328654462) (leaf 30133960830))))) (.fork (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 31073484926) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩,⟨(endpointC h 62 0 22 1 (by decide)),⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩,⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 49 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 663578176264681548157429039108) (leaf 4243725))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))))) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 4342037)))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85214097530891) (leaf 85218258296859))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (leaf 18144022454287))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 708149458509379421723259224078) (leaf 4260127))))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 31339772715047)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (.fork (leaf 4374825) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4358443))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637)))))) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (.fork (leaf 96214716899367) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060022817247728025614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 34638307680295) (.fork (leaf 34638307581975) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 35738356228151) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 48933972287557) (leaf 51132995575877)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 52232641437767) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4276553)) (.fork (leaf 4342089) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4309323) (leaf 822053845287203943693542785036)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (.fork (leaf 4309325) (leaf 4391245)) (.fork (leaf 61029271330891) (leaf 61028197556239))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))))) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 4227409) (leaf 4260177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 4391249) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4391251)) (.fork (leaf 51132995624981) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348761) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4227421) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332689936415)))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (leaf 4358501))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 62129856929871) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4309359) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555347) (leaf 67627952005219)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 68727329415253))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 66528440377399) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65428660084791) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501762104)) (.fork (leaf 4227449) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 137997098901619) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964552795) (leaf 70926889607261))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4358529)) (.fork (leaf 4391297) (leaf 89619124215811))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4505989) (.fork (leaf 78624276406403) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 88520417992845) (leaf 88520417992841))) (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4424093) (leaf 4489629))) (.fork (.fork (leaf 4571549) (leaf 105014166282395)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4555175) (leaf 4571559))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 105015105904783)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4571567) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473267) (leaf 134702591025317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 136902151184565)) (.fork (leaf 105015911276699) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (leaf 106115691307167))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262704726078)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4555199) (leaf 106115691389089)) (.fork (leaf 106115557171361) (leaf 106115288670369))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4596271) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (leaf 4473285))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))))) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 122609976598727)) (.fork (leaf 4587975) (leaf 114912455614661))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119310502125705) (.fork (leaf 128107668906181) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4587979) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (.fork (leaf 131406606491847) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (leaf 4407759))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 135804116164695) (.fork (leaf 135804116066391) (leaf 1163730740281207899548793618518)))))) (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 139103053766861))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 123710025212065) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (leaf 131407277777123))) (.fork (.fork (leaf 135805726941411) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 136904835915977) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 131407411798191))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886)) (.fork (leaf 4506095) (leaf 4530727))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 135805995344051) (.fork (leaf 136905641320661) (leaf 139104933028053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 136905775538391))) (.fork (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751841)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 4456961) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 98416021889041)) (.fork (leaf 99515533533201) (leaf 137998441078801))) (.fork (.fork (leaf 117110135758901) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 11677319179) (leaf 12885426187)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 14227767307)) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (.fork (leaf 16643981323) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 17046855806))) (.fork (.fork (leaf 12080930868) (leaf 13422362659)) (.fork (leaf 13825761358) (.fork (leaf 15033172003) (leaf 16643981347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 13422362691) (.fork (leaf 16643981379) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 139651667968076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 139651802185806))) (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 136354475212896) (leaf 139653010145376))) (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (.fork (leaf 2236427) (leaf 2301963)))))) (.fork (.fork (.fork (.fork (leaf 2302091) (leaf 2433035)) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3743755) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 24764350480) (leaf 30669930512))) (.fork (.fork (leaf 32280543248) (leaf 2236451)) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))))) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285155)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3792931) (.fork (leaf 3940515) (leaf 4137123))))) (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 24764596270) (leaf 30670176302)) (.fork (leaf 32280789038) (.fork (leaf 33891401774) (leaf 34159837230))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 19932807220) (leaf 22482944052))) (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 34159886388))))) (.fork (.fork (.fork (leaf 18859163712) (leaf 24764743744)) (.fork (leaf 25301614656) (leaf 32280936512))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2482243) (leaf 2531395)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 2728003) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4137155))) (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 24764809288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 28925558856)) (.fork (leaf 32281002056) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 19933020238)) (.fork (leaf 24764858446) (.fork (leaf 28925608014) (leaf 34160099406))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 24764907604) (leaf 28925657172)) (.fork (leaf 32281100372) (.fork (leaf 34160148564) (leaf 19933085782)))))) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 30670504022)) (.fork (leaf 32281116758) (leaf 33891729494))) (.fork (.fork (leaf 34160164950) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22483501176) (leaf 24765202552)) (.fork (leaf 26912686200) (leaf 28791734392))) (.fork (.fork (leaf 28925952120) (leaf 30670782584)) (.fork (leaf 32281395320) (.fork (leaf 34160443512) (leaf 18859655292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 24765235324)) (.fork (leaf 26912718972) (leaf 30670815356))) (.fork (.fork (leaf 32281428092) (leaf 17517494398)) (.fork (leaf 18322800766) (.fork (leaf 18859671678) (leaf 19933413502))))) (.fork (.fork (.fork (leaf 20201848958) (leaf 20336066686)) (.fork (leaf 20738719870) (leaf 20872937598))) (.fork (.fork (leaf 21544026238) (leaf 22080897150)) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518)))))) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25302122622))) (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 28926001278) (.fork (leaf 29328654462) (leaf 30133960830))))) (.fork (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 31073484926) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [29856974738307892275596510602104833,29856945013238511299420266272559106,186104251986542214890497141950568992775,186104251986539797038821883895200616457,204715715923834479875035254791665913869,26611551468874179003327384360587278,34887626399937359663845084713390096,22717804197570936019325552790081554,32886730854116157514563312765433374896712696565783,2177945403340812686520137377560824216293402,38944762046103104174287087970193437,22717804196366732980586534314741793,204715716399240931661029344854877540387,43567269502090665129625028923592741,186104251986542214742670987781759832103,4753999269073820604872522731561,22717804196366732980586532435136555,180786691055417244786286724495748370477,3169205089899514502266808700974,145237708848,3644650234838908657026756775987,3644650234838908665822849798199,24989711405599679413259709092335675,42269670743487100654289191162679357,146314006593,139865002050,136650199108,3347527697054309484932488564806,142013272138,3644632100508856551023087980621,310731423982984743921651790,3288099320137791868688260272207,3288099321908733349556975439952,3268289863133344097525284802641,3169281252668872079474821173332,26611640623527778859129845882032213,25962752021863400093065534578921561,25962752094399687139706233443356762,196734912055362772280015408849320972382,3624840776063483376198047174751,1644360053834124851057981014944967000494177,186104252075675106644611919399380095075,265862232723678548598829126245079847017,265862476172014914599720371987679809644,26936109646286007343011323707789421,186104252075671479867369263687937560689,2341300876828104719811334990829858818789490,43162096766047774152942870219264115,24989711368122979023220606944546933,186104251986539797038821883895201075318,34887626399937359663897861271523447,43242750948432238402841872903016572,180786690857339584946068513693184036989,3723878398533908730527130325129,204715715329584574506237204186199101579,265862476172014914599720371986606067852,25962722349988821341376621411569811,265862395022569459364472591800288678041,4575694797429831507103958143133,289791500535351403257753963260164870305,760349891013496714025773096096321950924712764856275107,148459851940,29856945013238511299404873109770405,760341120219373510069379499691123885335545539798700199,180786691213871151963536491380830638249,34888101785837554388561591848636586,38944762046103104066176506045403308,337644439194159096572332202881644892333,34887794776707811614253449079099567,25962752089563983807211123655053489,41657524977320113908159717963498964063937754140854,35374632025900666463176820036079800,32778889669979767106101143234613436,32778889669976225331238991000703165,4575714140242945341170752360638,370210605675735188022168430346980233410,44542568424457712653901311507501252,41945152189828673927506035142103241,3424329589804749168920475707445030308054542324329608958339328795054286,30830976061325863755319076650914001,364893693692595524530553202105858855124,29856974723799453788243500499112151,244591987771101040273507575079801098456,2674044785497858175912212893913,24502874109260193320881697697501403,281152329958145824537613357308197146846,1644360053834124834132871930343378427252959,3486193907448872446047302979808,24015571422417713554258430401974500,26936099741556029352577140663914728,362235237938739197499084771006273753326,32453915510862602248077773164024048,42837340469862738669863241236418807,5268800961895575607762986799353,364229079932416571308440481596694270207,366887535923986403054248095717254959360,45434994447018386152554990564086020,138790015237,138793160966,41944676733798531495709248820711687,41944914447302065171209562179834120,139867361545,139865788683,42269195287456958222492404841287948,42269928198736575439057253054943501,145238233358,145238626575,145238757648,359576781709455861038937973864737476881,359576781947169365753277156885713064210,362235237701025692784745587985298166035,44218049870799285927118155486925076,140938350869,140939399446,42593713841115384949275560861864215,142012092696,142013206809,142014386458,142014451995,42918232394773811676058716882440476,42918707850803954107855503203832093,143087669534,143085310239,143087145248,143086883105,143085048098,143085179171,143086752036,43242988661935772078342186262139173,144159052070,144158789927,144159576360,144160362793,147384930602,147385389355,147386437932,147386044717,147385913646,147384340783,147385323824,147386372401,147387093298,147387552051,148457951540,148459786549,148458934582,148459917624,148461031737,367552149684165356276360816226419544379,44867086978116139380684467528077628,149534314813,370210605913448692736507613367955820862,150606156095,150605435200,150606418241,372869061667305019767976044467540922691,372869061905018524482315227488516510020,42269848960903835281478738002481477,168822665824880815809187060275447238982,42837994143311386508185462827782471,42188976845453308407842385458303304,41863963074673623860926996015354185,8762595218031459531729811590746442,168822178868777292876783065939612930379,43163225779453746131677400647471436,44866631331544772338139712624660813,43812183745658419133560577319637326,44461220852975272587126889360789839,45515906152365159449172146427662672,44461379309302662587322272380752209,19148456740462739700920832449974610,44867027501375695995801217406472531,164843419934070030979772996301038031188,168831753433968778648032147968334369109,25963197756440607443559670334099798,2363089587490082194938755411020796789330263,26286993318058866233089087030530392,26936753373896771997326899487871321,37159692081219635016118158491750746,2537314159353602726922352380637617653879131,2537314159353602726922057232732438301053276,2931508511770125558515583160669,24015492194258150859044622934249822,26936753365434291260024493385879903,3644646608061341711345616720224,37159692081219339868212979138924897,29856945022911246147996002355286370,3169281252668908119266956415331,3169281252668872081673844429156,4437086614293784211702045217125,4417277155666058993050818908518,3486193907448908483642562449767,3723878398533908730527935631720,3723878398533872701730916667753,5070913132336882697309108834666,3723869935610413541557664485739,3763492480381300689683561189740,3486156430305742534773857849709,3644650234838872628229737812334,3486193907448908483640414966127,4417277155518394959670354579824,2674044787859293618926168248689,3327698894432680633322242052466,4753961791930654664802058637683,4753999269073784576075503767924,4516285765982939033117443494261,4516285765982939033116906623350,3307908778618033211142551572855,3307908780684086572792720855416,2733473164185317259833700913529,4991683760158784831759117455738,4991683760158820860556136419707,3723878398533908756920509665660,2931567749578026538715247284605,2931509719957967308410813944190,3248480404358026903089242706303,3248480404358026903088705835392,3347527697054273456135469601153,3684254645279851767947855532418,5031297842006212819711761977731,4991683760158820886948710453636,4991683760158820886944415486341,4991683760158820886948711502214,4516285765982812925730270482823,4516285765982939033117445460360,4575694797429831507103957062025,4575714142308998702820923478410,4516266421989107470946063880587,215350837716757361801984392577199214988,3288099321908733349558586053005,3288099321908679299764377227662,4555885338949590164649665761679,4555904681762703998716461060496,4555904683533645479585176228241,215350837716757361802056450171237142930,4753999269073820613670764810643,4753999269073820613670763237780,4575714142308998702820921643413,4575714142308998702819847901590,4575714142308980677426222141847,4753999269073820613668615754136,3803107770711970567276613079449,4971874301383395579727426818458,3446574990340905884941785371035,4892646137836059539611008307612,4714346501600092891192249684381,4734189810446059357422129975710,4734189810298395324043813130655,4437086614293820249297305211296,4437086614293820249295157203361,3169281252668908119269104423330,3644650234838908665829293298083,3644650234838908665829292249508,3307908780684086572792722690469,4555904683533591429792578015654,4555904683533645479586786840999,4555904683533645479586788676008,2931567749577900431328611144105,2931567749578026538715785073066,2931567749578026538715784155563,2931567748397308810611199840684,3248461060364195340917863092653,3248480403177309174984658391470,3248480404357900795702069694895,4496476307207549781085215986096,4476666848432160529054062219697,280485769175771769356346497237945356722,41216362206317068411627154429088179,24014927634359034497631122274652596,25962603507745050016945417319616949,24015492194255641957726612923617718,24015492194255642101850598434673079,26936159182022499016046890506031544,24015492194255641957726612923617721,29856974723800339592255804840251834,29856974723799454148540266781774267,29856974723799454148540265976336828,25962722379003041012127721604518333,25962722369331634563314672255537598,4555904684271605314527447880127,37321971167507623768632019378082240,41216391921713714539212265485668801,24015403004544226530929624579445186,196734912055399040054784000507092537795,40891843652658051479112226904379844,40891873368057206489992163032306117,40891873368057206489992155247579590,760336735714396183146176058533612754111600567121285575,1287202962678927056298359362745851655836206944544625096,175400714450346771851381695739424308123924785664457,760346967296467520820031565527300628196470016733811147,34888101768912445249870628528558540,26936753373896771997313703469289934,354244615838900883189965544579389297104,38944454997077481061004461380473297,38944771949623418457329287430148562,2896563935180329289225474785376220488995283,265862394982955378107340423002442961364,265862476172014914599450145013847560661,30506011845625926320801142173077974,353584789282056866021444330250694627800,36997412994933269703086823033672153,36997254537398282319101285043016154,37321971167508361692587715123876315,24015403025096113002293316307947997,37484250253796350409202527268966878,34238985495089327314007140776120799,10544766670267242386942714080437423178983288814222006817248,24487601269128945234103818266224774041730748897,108163253709872121097190598311940256327146248868324,5796875657428084449431003784232917345688172809172927061581793805472235,26936753373896771997313699174060525,30830976061325863755319075576910319,7239232804119049745371730425634590856876680098575943128531986326589944,2983764622806425916698300376969265524183546,265862395022569459069324686621476655612,265862395022569459364706811967606886909,36997412993724048735567014506140159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3593899787059714861042579421627688720445026515476596893279683143516050423567245914040120911363864825671222491552788630314641231739449751876898872321505506231226972999807635516593569043803422267099260969201194006247060924678767114096462562301823991860501508816106514697243325941542843722034499342390812140964124668796708474559175535286524660361524999334779819164815003227370361395701619012272559963473169188233867402842177336939717947590450266940087815728828386510008312678281111530120263059264900975529565272067068936192337209613101820733596488846556232950530079126981562139265620215891419017787334910295607872734026920542537503177639441028683552719410078143547801136522633890506952787072501028349050218028302430313006383457986509299765869601508973039650683136613433968219220554117571393151622032640413711849879392418926936973160536429639962502968993569507733115103457587196501109085406394827486122316821532794978665267058747306489386720053761013734536787059589121837978262853141178269175360089099320982247371498648835176193695335002697289665188393458541339589840729558508386293162437192491777442475991119779801518341807398264218682375350477639741948426630236336489210214291661204790142261285265669871049596278813195189208865323124740969299021331918167655848978943702767391022053043504998576373915883014368854896915353823034582267087141944245603918395294978587680713418255102491851445887292708090331288578931169750746766580762630407331424457384613616444647176111554892695607348913485029892779345936858460249451427647953018894201151163385819345642560118679337613762447568197146646542000953939886172803522672767779129867212681786863873217298984582611414075963262040527374881929077401528759806337254719035350953747007243762227667719947949978560185557246598997156572569420508433489538123277971886298632719512595151618967788570470338133075283677636291998585070869241399870315203533532277882215194290401789233513616001323369024816773869583686299662420450236131629170528879830235261525047108994988895209303112313619366065003535324868026361411101066001936068183813115126314448884196691353036368443910255409001818676130546750584213711136046766695398511534022668151453995157810959477752351285954103500333195213551897285657571762405729532719115004272064685958868062631271495249107052277802328045213533092067602475488633207343358877471466026266333749809465934286390782090551639038510340262039530753164208565469722717166374706982152976633748452625843295234677069853891296494525384038380618640598341900587332860956317476319283820311626225518308001444994387429891950967716063084082415879755917631721209619070053938355720489692511403780060357743685059756105524591506038619508903989534356555217183894864855737968253802328148351401585778377678729959520733936804411300455128399111502860391665205273557425219693956040693745483925391483617922683253630393773011962929518298141457167305640465444457168179340467727767031202297189584743917315060519535518747335725517551302887500608960840362318001218751393772348335505070083802147365330501185292319625629231789299149908784718126856772293096352396380901512061862418177473768032381004428081945441239917141327924977181920992721938185726617438071178851441146479665601156971376829193129023251920542468932593089525417879002103311076542912356213538625510020735728884704053678840972098142515170462063040769642731464614597904277138502324881721824672446253495419691053848993166239526070312533890625584721000785568111501198262861305387028081117987593030557930855909451804261869074944642620404732938801077165881984424064738430550411730318435104222762132278672598449263626308646012946276408771786143653577436494645275750201805987557860933996103208094316177061055504737955315528819563219803802835613574477417093032169770521947017812829721681993111876456328563636597966472642387665642522889438368567279542309573031382018873494023825918016869263410595482148537833158870021527315916199685485550131821242203516052312699831957617187482355910502036079891624615204296570531792731721525156505808803043474068974873557071027331780054520644720718499962111428416839920644423303900359530928785241208911452779933604621023475643837166797390032037918093183289570345829488989068517283301910374496397241982448908215909146521716435038603599788188333641158565030465518845128638551908483406153463705734631561505058550108144459323734950962952399439401139591912264136240276264201563391417094708791372468537567485802)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37321812696675042520708286523019777,249905249019560549562810733912290759174,36997244631460116396829827500610055,4516285767311230720409044390409,37484250257423127868046414793085450,265863855375867962913309200399693517323,37321812696675042628810070742700557,11770942771933746296432997688884831961569813430539111535122,24442999790029673023839656897578054395117900307,3479275619725248328983523385117586881175982613,38944762012251852933385782236811799,212690516020761455292052988652118086169,38944762012252443301271329315492378,2983764625483951557878559356415707923288603,24442999813296436505318398341138542799347356189,25962752094399687247816819930993182,3961659608259324773984574411295,2989209139297966947522438753201266093920800,2983764625646537728249396515536126483567138,106066052055253374378616006709090222466923001871917217854329380,760345506196178255317212481390793485834942721522864678,3054543353746787132507406677828165590520360,37484091789007808107531414598554154,904041075565377921909525143115272847847696676619227691,25962752094399687139712835882324524,3644650234838800511252675727919,372204367015233805325378681560091398705,5620408538847735341439116704470729969573630517,29856974723799453788243499693675062,40891873368057206489985562741314103,24015403015424558907461287151800888,4728248030571272513877362856824835262816522810,204715715834672574343773432228915319356,265862475865002155865607695309296112189,6228714459395092602411700974197540601986305048678605197886,4516285765982921018718397141575,3288099320875715681430851162696,43486476661956663344217073532375625,41216391921715633288841700593537611,37322139533397595678552304642298446,37159860451945310204367207345001040,92815613478567410360157761855444102863691320332882,38944732330706457938591391767597651,10544832519685995402344480995411874415589267173789083832916,32453905642403350847595833979310677,3468626263211251721694682523241412476650487460994639853215417863549016698676220506,34887794776707811614253416866615899,265862476172013705378482625205320028764,37322139518890485843187749662102111,180786690887019922300633359198328099426,5031294214637899650934769095271,4575714142308980684023291908713,11329965592705742302116361449866802615818326635,25962722369331634437194090674426479,34887794776707664004217072038154866,265862395022569459364706778965074809460,341258444614200906683808091031364788934652587824747127,2931567749430452586125570871929,24285243666255628983397609171373476703929541275561104553469538830902816112379702022780,268524664176451282985383825773166531197,303081509101040877041981006692003091070,3644784427818549221708359275135,29856826164950110498593756398719616,36348613616830967416983647238525570,24015571422418008684149211246236291,24487601273116629221458566622823972569463329412,38944762046103104048166506657518214,29856905399157254167244872430817927,6228786307182565075845311304769719412675682133601303859850,4555925234239507208155616023180,4516285765835455165716335202958,41216391921713714629284258033078927,41216391921714895220887385137386129,108163253709872121097190618865302575331717933470354,2931567749430542671314674815635,28558593474646200765710439315116693,337644682622688423272516633379289797270,24015403015424558925480083706876568,36348613611995263976402144514282138,3248480403915305045320213467804,1742442458415276322546730454003616658526881,196739779883222726952794472682973565603,204715715527663444600999124053932511908,38944762012252443247225932884710053,19148842992262549350840910433325735,28558870798603771284565122683507368,29939332398731998819752833281168043,446096283949101959950209710,353583896776798888393265819896591225520,1030085803425866628615685378739,11683460271360928952060639893885622,244591987771101040273507575079801885367,52093929536524157817531,138253991962742876746046859520825103037,760346967697946270602603762683033794519740114804871870,2337505251030925999026462626497,51025628830409587632289772642438885905248468915489325086347970,377178135908714151525500190122170624356100795231703748,354245183993966258135752028319805182662,1611651070329456825902422628406545120236232,29856974723800044570495402229895881,446104400660633770826765005,289791500535351403996074101564446773967,180791640716103037802978328794078909137,1742442458415038590909604812374814252602067,269408099157023010857464874322448136472502234062623448,337644682622696886934710375181049500377,25962128096455789640779783964758747,285803329829580036330057194135986016989,24015403000916416018380015402783455,121319087369427989526499044688662689905019254313697,40891873368057206489989958640243429,36348583901434321181318742463746791,200727545634048443732645679314963469033,993845963730354090201080174089524756296421469681980138,40891873363221060201438898713957099,22717804196362452921568692107743983,24015403000916416018380011912565488,3169205089899388377286107468532,180786690857339584946068513695331816181,29856974738307892383735677410906873,22068687852419423748623281525494523,25962752021863695313034909334672124,22717804237470210811408947867816701,107069113233770075964654000251119853755270839671903934306423553,24016086405474498940258565040116486,24015403015424706445376282910921479,29856974738307892383735682780533513,212690515951494842859704873955001111306,1287202962679106736687261877917840783126101621098418955,24014927634359181999515119844037389,186104252313358385261837534523937788686,37322139546697403061859105378800400,22717804197572707068886214955799316,24015571422416532836517127920325399,353584464743682867896637870471059149592,265862475865004573717246933364547752729,24014917718748576448615305640973082,3644650234838872628229469377308,29856974723800044570455812294873885,196739779833647096794409754901029819167,24014927625896258540359344638300961,29856974738307892383735677411693346,252563705030939839788697532302248219427,25962752089563983933305310782460708,22717804197571231167230731606037288,92815345907744629510584244440161448595562310865706,309730732342969082876227689542533976875,24989711416483701102559725712347949,40891873368057206742228926537700142,24015403004542750683297541253534512,1524566032273753859441949344028639831298868,24014927634358739277657348667314997,186104251986542216218662715257657103159,354245183993957794326849152608494523193,180789044280397931634582743388680098619,30505942510102213371353362469262142,4555904683533627465186666746688,29856826167367962083766625080087362,36997412994933269685059215350305603,29856826167367962137818616701555524,29856826167367962137818615895331653,353583896776796470836774495817057768263,212690515951494842859830994535776785224,51026487198542791141874726225649425525028707017680995911308105,212686865157322237048653658938628543306,354245183993957793293813470082250150732,19358429900718753340938284327334579892807832399,359053624936848659371365202,41468604950067456086871,25962128092829455029901055595909977,455767690506018993347859292,28558593473437275036170014327575390,2703702151933648721566110946143,220660610242190476886619678899851105120,24015403004542750683273349849846625,4328145468409266096091802047332,521084514452082658616742760,285799435458380908067667400713003307882,4268724344014864689867306308463,25962752021862366931282220647486321,24015403000915973224453653729416050,196739779833645886687998519554443842420,186104251986539796891247931305524663157,337644682622688420911333418336500749174,2931567749135250637747737105272,24015492194255199235868844431807353,4991680133381361948492717265788,186104252075673897571218367574496777085,206045106109574001498440136028421133182,24015571422418008792240001423545215,163706025371166080703984609698564168187927975170946,34887626399937359663776897543934851,38944762046103104012124512275960709,318370714077836973693259138017022382982,37971087502988172222401559665480583,38944762012252738467188707616101256,22068687851210498055109441380160394,40891873363218994166102640828257163,36997412994932974555168432090944396,7258737028256486555223204376569227172493001124298788967310,28558900523671824005089457423029136,38944762012252443193167342312887185,311059554472671179879322269063951553426,886076297394590633977636705971720177801356552846807958,24015571422420665123382216477938583,24015403025095965428340726094664601,92814542933886252825460944645216400648388741108636,30505942510100884899464909291295646,6228714463779597514417037719306912500573328946035108549536,196739780002064969100751384399824819105,27341341819169328790467227894780834,40891873363218994328232227413595043,30506011840789780320484844632839076,3724019843887875353464639591333,116933333969600480352173641170382078465030152786854,29856974723800044570442618959860647,36997413005813749779671864846848937,3169277634155644630609611985834,2341300881777161219535163002560616954565547,1101598097845098906585030333685321825969498710929839022,34888101768912445249696905691370415,25962603507745050016945417319388080,30505942512520360158487805540701105,957909102869360940312429130533429382574964507863978932,196734181581587359190634474882099352501,5387822154583283352093532558262,2896650335486922270927977336381814061732791,119857585710319015125355296985217002404918193132472,3644646608061341673967591003065,9024291662490232695854643721938802666115262694427974734782,24015403025096113056336511299523519,265862394982954168886372903193915429824,3169277630613869768457377846211,265862475835275876673440246468148990917,24015403025097441221909818387502024,244591987919657471765194030958567920585,16414960158396883545069079310821212440557261770,923208409788094064445799510613870426216897841039440450599480988623,353584302434888437111859267892788925392,4753995645838190659735691203537,26611640623527631177082060466328530,110356576607101794592691302802657426512433333408724,38944762046103104066176495039058904,7441366580326738010618409996212678842314710089478284981836557233820638,30505942510100884917547477791118304,3005542694289365972313261200399108604367842,13247470273136470256880532799456103688979977196,218001829662727834746766376423557010413,13535766957514602855769062437009804349227656935853673878512,42269383506330724898931301593289713,13247584645232411431826389220323778929438594045,37321971167507623768772767603921918,24621405751618486094738063422252321976025551871]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12711765156236334356170878852121331921382636106991966434762271573446062041272113323851014920904414368489062224094412419781843454390571622348347419332757042227260935992289855807184823193551413235930870426714770743027752918398007545946799343887850947237061793053805767340753936782434710238786236096605254517496133145714277378374933398250808378668329430507885679541925014127876092787544808954598919974497457627916187047552237638416772587776848053899079629200170773678627352936669212405637799132459661464775439631845024077618913136744006185511419609746263896738237364134771649641789270539985096296543717876017837997124156001225282331311098679445089095798380846757644478225267168116801500217375673700617716803845699125699643765305371177720692631033598315083446000866496668352486142942944787027495790375092717387442466812345945409582429757721826855819083066558432685267673613431958976782346902076748211946900021003672021509439371993635672008561154728495362651026810066563238795033666135740897826087527227403174596713767691193247592543178768334952209068513503244688896773143884195168843223505511963146302664360072275945777321605925911198539999285801043047937230769775243448837679971279989987091025219255457566185749836867870795761583240169442978722770943350031757033174531811205095258177314305568775789262622812777529430123969233409105784042303430732313370483594515499886064141400869940211216712405683131075628212469001266441014920114554983663724377990230829978147899658099954339619739868564002245917420310099092005392208312050161899087538490726909804866953767124662119198831755090577114589360458185903168388762667871595811950664872861497055637937579057095627120106942663808660052625188452367707099940132631034643967718811553238521809035572606400443157952439686356764157592806238647857647028837882916923728495820385308895624711809391446215552463426057067205421647502299932533421421218846413135679363369151020574554697095020603230244058240285733229466926974659647379376916424854406034959289698755394247271243799388565582582134249794780721452005548778159851836176032884200776799750428231364439600987874316348573444992841803760080456963956936079895883992979058691492116275737016265486422193065270978177205665140567598579530017196210752764795420413351791106938113116262436339483438041680076921230100142095013303264940718771624390625121899459697376394877492518656491345615523705229387366885612922761984948167559251348289146250319859143683496592470314363393574335370207728476928306129786321629762342225356320206463981223387382543775084016823702969765632043991305049114063374972638275086665653141091114788256011627824495269758457492015061320839981627216151570341037606529667116680619484684330095185569990908036401476460469454390388038434431648033885891712289987936915283564006428168813449612234154653022847532736285087518821398144834378180214111772072859751244989653032918847348910386135782242845561853349557546392253474037120512618158735514762993887064181877499089712663268142189260737058242797483770824248126285928343065847752276910494182709040585389677140131175488294333366068149072053844308134487316101900465129737189910300002301226217068963409145539501491156972311146981852061446006648863434411055650712882077041790555337145391178482830647560092024993555024293781357721444795365128461767540793837375942291382984284691506406202608828145946652441290150157724186429881412058015376506199146357032081340006621176943931157045992097221564100052899244726411400641665199688608461813219220288372901353106629671888361013694795479384964763571811864441741103533131538003456369436577960807330219890551744901199874875338446604666761340088884826991632318063280188569071334539787907229564541884362591979475557881331030554641971356382640851122313853689926158318627392515063764838922554312768280257397128673544140338983343969037772789875619706778794856485015954186851967395125814129322842830398220452222995810251264204996814756349784422575432096727708459467454059490350089798)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3005542694289365978359956351844898689717248,36997581374121425610610668426499073,26936109651121710621469832621757444,36997581370494795833821169830859782,22068687892318255800852101250421769,27098388722901556467015580289274892,265862476172035466043487901105787507729,4536115777825355249546074100754,54455112777958980424723,27422946905149826026989546490663956,1426203646406363384273394832406,21905774902143333542426947486848023,21905774882800077508576728058008600,3288105366537777359709937374236,29856905399157254167244871625380893,24016086405474351366305971874010143,3644646608061449813135206028320,3644632100508784434046025896993,5268813058533514346204580942883,5229169955971864506967905408037,5348166961139943741889718916134,5427395123654208079483262866471,5556140887739887628072771785768,5149944211604387308210647143465,5476883707463961467058070393898,24015403015424558907461287150883884,22068687852418981315028874801878061,4991680133381109777699910095919,92815791955315706860669404624393701683093110199344,25962752021863695313028312264905777,2931508511032147689380639904819,25962752094399687139728229582410804,24015403025096113002293315771077685,24015403025097441167866622859056182,265863855375866753692341680591165985848,20609344901607516924808611812545593,20608176083081965570449878471054394,92815613549351460159653088423135823519259230671931,265862475855098635551324661907005346876,41657524977319446616675792362226858838780171883582,760349891013496713360023352633017666443799748428108863,1611651070329456825902275018425158424859712,14274088619335996136739946431877354068587582529,13471261792859105785240637401434445707944924227,1652315302430981793917121879517798382528120207743849540,110356576607101797108096330946540970069349691233349,116932263533857536659232071598319016421005533418566,112692759038186976157081186305158818958779754252025966721766472,528338069369770433664980045,43829788191502278693966,55635704398676391728207,27422946905149825990960749471700049,26773830569670458164952863059579987,8762981469831269181649889574098004,42269294315407874408901713030386773,4753995642296199598409037419606,4728297049178066305686955455784187424462181463,16415090826825213277970147000060725303100576856,134472424723062405850555017358155648994134124172377,361878330502741314091752496184160808334368890298137045258754911006589199062109,4753999269073820613670762746975,26611640623527335993148079799014497,37159692092102476203906832300872802,28558593473437274946095822220039268,180784175838518508550489500568850273382,13247470273136632803360660052847333672761791600,36348613582981044467807019990553714,388070205934956382462776437,200727545039833596032168960623320175739,30506011840789337598651277476893821,3495972896744041673226151105666,194750936535881156862761511874672274102826211316872,180786690887057399443330880924664697993,1595404420911676969007388216165292910117578776242132106,25962682755250377395092883033855115,307098004867506436405859468,307098595055344753263907981,307092691088311704374088846,212690516020814649356227553649929000081,2177945404801116451703865372547618703938706,307100366086913007689274518,307104498373784689021686936,307104498373648349579842713,307104498445846681106125978,307100366303098983942591643,307100366086776668247430300,307104498661913910103643293,307100366086899813549741214,307098004759420045348967583,307098004759534394558256288,307099480607159876518810786,307099775682994267694175395,37159692092101738279995128829875364,4714346501600092891179362194598,307092691304484486487872680,307102137442643678262072491,36672854840491326939714692990801068,307096824095715345620669613,307100956238586188086514862,17841979199965359313391569678112362259917837489,2613538739745701888620248441083411248321714,2177975977045039327527820152605235309057204,2613538739745701888620100975307372582278329,319035328422428814844518722590063596730,2765985240126282343222758769305511493244092,2177975977045039327525606200921858780468415,2177975977045039327527820152583231652762817,168831104307700759727837183830066074818,12132988410529487845262913324741374078703899843,307072276311779123620624001679806043334,92815345907744629510405947224286238669395464721607,2613538739745701888620247702460087010727112,2482868981214209567732592672272606663414986,17841979203953043300746317296931891835472057547,1439800540796144672116773785118637624886738114880869580,337644520363411592435929861687341356237,13069576964274287034289060568319288050555597470766064571598,36997413005813306931700094663300306,180786691213895330036846605238414873812,1481004571746467196229691425695015607833813,4516285767311230720409042425046,21905774922697433659117078279460055,26936278024267008336379222115620056,1524566032273575561013901165051739356894425,2814859607020515796908202152946818590282970,108681862806460609798202001888684089912880967973136890016666843,24015403004543193477223899436586205,116933333969616434252208668891460359412122296521952,23728934877907250036687133182407866278515840226,1481004569150229626816968326747570483336421,99389828180382568542418608468330082004716763583718,2341268975356205881830385299460412090520807,29856974723800044570458016686970089,1481023845552534834158399017957915971818730,303084592265006881779170916730778555627,244588336937369965121498335066463704300,25962752021863252519119547878773998,268524664176445237913509825274187814127,21905774902142890748511584419681520,32454083870705731396463146419361010,40891873363218994112033057020744947,25962722369331634455210688206869748,446104105891033157854139637,10142324025361441522929803233072376,59460950016292130455031096337237048211141885675867758863160573,17841979199965359313391569678220470654631023871,265863855375867962913309200400767259904,337644520363417637064811762051101103362,12177148849113675749581782675576498405100328197,138253991913213185178547718289151759625,6228819238102832830536411898198665575206750208203872376074,110715528933511044834394358320855095165261975753999,156867321842132405853503949265734341905,168829806045311986642802978378218902802,20609265639590651898085404767032595,20609265654097761733460954863506708,20609265654098647285262883978876181,20609265660144014235084579724989718,168831104238376108968440537444916794647,1436881192078430246597674869455072546332873485742150936,168829806045304732054867622475435775257,20609434005480475819603176643237146,168832483491746767561028375376466154779,168832483372904524527501631934532293916,423416289119018725331997151569584156499531067460146519291637901032575292839197,168832483432325647298643600667748734238,168831104238376118413894083522633012512,175391526543324977234647383016854842881073394095393,38944762012252443301271327436412196,13247470271141654707542183709920043630497731879,110282352079558660798148320070601124607288627444309111663400233,196739779833645886687998519554444137770,1486468365370321746775119793369729260950827,39025871835158922066182000131118382,168831104238376111624879770450149119280,11330003714300209664983233644919102071732835636,16458891953818143569227199245614054489710499135,20121338874996278495766363045926210,11770332094436474328501270806800479906756419795591598871876,25022819157882094581301360818718439939806467397,319035490691580148676971155506516596039,2613538739745424584006672060152234501346632,168830211743020449517901954486183040330,16815703876996580739945405455302284090326226252,136925088326930760595301629074065331535,2765983910817117282836708986372251904775504,1383053771122908542917751762244712368837972,2765985240126282314206768085022545616967002,1383049117608048065894042520344223421175133,93547434945351216968610048188526057550922482750817,3451291181373806332445856410889188906732801794919998251939112571802991,200602429819953483517206547210033536046878400320881,5546274849882225553863759467890,2765985240126282333549581198856612412265843,9456343611320067686681428618134134549719324024,196735561092470088985931060166139614586,168831104119526621087579889357268850044,23728613641384072687314607539654005158759699837,29856945022911246256150563133101438,303084592096632528441080108256342709633,30506011840787713978833449515783554,16227710442316818661999646230484356,20121933105565474863714454917911941,108528628961250020844504315131020617947754912650631,760336734777601525342661610182426890337680450474513803,5051644133873924429235392873572584734451756829772009969038,40288013329350044784015,11181847812394293843121745097307225651888863601349279258001,11770930726238544945472922335649703938685632051824454702485,12132547385307178685761299984929150615064679831,186104251976636276576748716324217427352,2941563158437869562961677030811,11330003718288299300530054297039002199210202531,3557386304838537518632940724839010814367766005193887355788417654072988147019683238,2613538739745701888620248693388344474080679,3451291176753050201757534974611496113787117589681560130261375802152363,30506011845625926320794537317668268,11330003710312931325820559059616159835380520365,6228699490694698567635792692365897542267350904633721132463,6277862081623538661238220894590560770330300541696900240829,766340586135685871733181340773652901229086716246529472,204621648590929804098047652015202275942378010744258,1393965405687933294871793211924448415192517,38944762012252443229196140943807942,20609354778515818391597085035894217,1383058424394796122671637311369066266924491,93547434831016341764304362886374936986747638552015,766340587027753799275356223529481735514336597623870930,12489789471920302665352512435828172856983033299,421300193161349456946716532145041342662153876021101231005856732635,22717804237470505995342924239607260,2297891170954439507351533884895,2765985240126282349266649871514919418336736,168830211743020448927462028939401532898,20609265654098498594386786967000547,3054543357803358213936707766430932039308772,93547434945367169327330516980567462002599309743592,2765985240126282349267387741277867800401385,44715231907040337171946,1436808116996716155927594369992978168182640068677473772,167497332031996844861585773491793434094,168829156215831155805727893340061210096,1383022527611693783589144779285969972532721,40972983157109482426880936254576115,108680367090832823460767594757881668212530481957967941880649204,20609027921241969256234967634843125,38944762012251705233330202360157686,10036516941961326935191325328380386190190745085,11230887676644313469867272234089114828805481027190937523710,2613538739745424575543158088905566336718335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 317136173210456534643351113380362751439247235684583221107673810902471039099643264547181114520121981408140584315660193797610760451273488550310635672413216893927588443590353420897713779218890619335722218265813147978685929056831954454517792396006729081849908243534824498655859431550801283590233506946475583910849742542317319717539162233239246108863366437916728833858392682581592742569428173331523959384569257022274197902660258948185042850295835104742574738530547854599291853349126372371839069488688831908673099010680098694930525844998678056128937980867426986989618229019150278216413398081216446405402572541799080010496971053627618625834368421324631006376238008139758831116010299751425422998033685661329303610841183553791183762263512942811135754662829214761765218823638327737171733653088938461332492162294816231683930309332096513835883320660722885795402977036869491526901913433522959383856857712043721141339073252085284669454805367057190560030896891161656667010991455290035604625170483142967478752159395413278844730301392573353317069915659186244141863636479421912945588579894170450237322090607883807373338130885763838229936015455644356286388446858021646484555572246528647943655397516327455093602199306546762893967827767942602051154845827828889556007429561496764108850716173004248371913950597497395802602915480857763874826362838034348503820521124497182029689554877073576576638005166855438396586206407088708472376054778900305164744614153375633578777310426491801146530901192064680181462290453127582941338661447471477576262015102222332884593753167495549083416957492524068737160923631055657818224289819516593879087316327122313505831163634335365456323278626394518324901940972549713528335286067490769549529433735094385180208310393571283837220161155025524103084896082506883766534137585809593085209313299450235056210629387824648680216845851234209369441318790584615115181837415988544903869820337931906225258216349011973833444363117457486567793167924323732330190138567298591294658079304478601278423096648237767759880077303052217589441371768703928755781896213705022217493799506237833405651150952942734007422591024308851972377163347306109251086860404933333829399542822577220349675976709659344049621499608425631319905482546257531471574633712653776476994379983751599073073278817025573782792465272573190362678865555654740366407165439366016649647896148957004976245446879501481250351760889315761838981775263711936790005209823082493804513388713289074445403174474689757078901879724478479808251167871660841760570697790353037887710724825229690947207792377764702027928116334316974984630766961933572828727654163974945904476390591286654832138655418741240940279146056784580070676814055210252909947245518941319826378897347475264886907546213347029937806798515038341200059115457483495781405911214770874571477976398464775009488777829670269569326507624678883977083081097810724678263841217459772015028761484722053116067550466246856094481297944071122471000517478767607784417767179950546770727831964182299073684045672608616910593301969110308618748142809786125820982357312824225438957974321424180784696636711418458359068339061434106680371399845708350888435925035897612936195732121126472129002662428410940599408711145642291572390265415375878949920846463187141851895689369099145013977448704699611765234323986168514005726515665921616958273636895727511116650077874883874654468163926667219662559392768293487892722965323950647551699105132091703084430064606156535904160178823984386955769815492990281152421695753770095675605130669932372398492813705033253241178147177851652658231118060548065650566298935693655234230200182750670078265536251120771911333930340555037835841538038881098978190421495900681475530547462606293470238623933714386453766562041548210982294544599146257642453387190493542998200211997720708414338428433456793876813890348764719497815314207283383158342427962014938891244260893737538670446281467373452659408533711067930213445207423292656383028044980209846720589628555648426795866475296645850624503636460650039224784633176857932121572412437108999264139576976816063497119542145853269762673390209791733607337426591853170401100439998379910246996390151193796)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1225160759354395300949226994085369251141120,319035490691580148381606974190956975617,119640661855513133598888466599236900354,17201266103293869729780190409168388,20608176126606099576227859172464133,168822178997576253388018594741207209478,140912772126181487123359212096377624071,38944762012252443265240331392652808,38944454997077333360948881503819273,11770930725506812855899134660351713696553201070759673763341,904041075565377921906117698301859367216473538402981393,94419037147318265456660911216824030682192777993830735152879122,28272977366043351003842411780316883048173953139762444359884879494509762068,2945653000388657905628427892052766211642923,13447936178311039017946937758885745457696465783563022919544720794457372429676466956788321864629612834268094511380648597412727283645978210,2198832996892690588942999852647,13247764333598466981726921531977709508840494696,307095643288027399213291123,15421653816547025895104874669863736624165370937378067668344198719607390267991365260947,8544983073352270064895914533652095196027341313582677462832573613889263349755309789605307016058524,1003475097216361369366304554575743797136485645535997275718626816878099843331738088581003509723218034398937,51428246136737778229263959115200977175628979968596900705769210,573444106718222950990868024676860976014759735368380180284897141467952291503850222156959774299726318507839,8544983073352270064890485564626931002765733005059679706910823989546109693685203926557572361983859,67342073884718406270002125270144781359847163254169574890144580134519941609269230997446014854957681761674120501121,30505982130228099601588701602027397,22717804193944601282339434295203719,15421216519572769356882738580208929508882798542745749581501964797915743137240937764770,6669938462343560678412798082652323909996810060296538396580,14605058252898962407063339382904779,41383068744695188567484432523537160543757204639053561509025755,67342073842161341189329500403883369460974180773200824141999841571785220888625180532073357007599698951392641259505,842214023560256473599203739594857421683470524297843663366549881744837571095957730770787621631669477414908,3186931230757836545946581677832298395395443898525314532438422593939460209428928510,22342886072015998947969722262077203484823656631044044137899100218290764986263005304831]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2912611351566613426654056210731542581111459102372324140819169768256794940046582889485863427297463631315901897635152147691671741739645356569123191778451828328440637905631759946897677509025182495123737690215852935772201472538405585557862154742735031063705704391767287560266609148667212002760053392419356337883788529521638627070297285106018608695745506652309656244172918160813633693142420274604083561994960334090769258422994531220562305406321212980712411915613109713735239229743303663520319065593881557941258019921871209350226338073421113424810559756845393153753116808350406611208997612579957228804050017083479608440076230701792112661257051142652349119796535969706738505539405501002130067493153404113482299647712110830143677737297627066877160834713872343467381964069204727821819711578353161248375963231782761166105657325272943471931679895648304806452392569540048856019601350824297059601074301564490297645669835086651081138686390229122375724898144765324218607833356594450006440997297894485909393250621937489744294486748727934811514296261164257918256331004934997367099657859912135636078054102983666032008245069609403396858495367910816114251671619325600948681786328539397604989576043138853247461853964544991279874388834664865932367812917887105287874168938177386726718842681568740140625365162453877018098910590552216530588168762261492384071789672593883889606209731299056767933074703240139579729479581457971056810454812641197114118388734665139348748086089329122331356016821478271247485714226541773946840144227019376871302779237237468072500863100951327663859063491390526511743074120500374417898945976736273456444098331355380086649064855880753120106082687770536281256125584240604904033492988309324275371683647343827684656301273590255958809335047436852289152900826217590692042227302104605838856267265014666798689779801604163407645782132230916618692872973678075730354017253593380606614869697996416520116843023488756299039434250889375771266626272297719144281598924519406803275810394587635416202673170174068564055128080971142007316016570591656647712625694191461788976990846523986204668088958812513729753192959030102749224562464789989678865291918852498891989564723752690863858258019204952172780326350631338828603326128021282280891799232220003935359604384982631753428599031595402877688772705654920289274745730637967076506430722961416824157393645015278621195260334006226031159384637874817488321820671347803115280952725420184986346342371229574208804263246033012084589448252865792017929531254034687411575449189613252373570610942194883030813508658526334088100188259087675456432286548745772764891987991696124986239928421067934425318547770167076956454807083397884282751586805974536067599152597283361819455883501439349159419672635029188095962712698729996065440139780358479895944124608621257439033140355727166317016171406619963272843461662285419683840001169350707932748737201358177015961400810295515071537268324450072942582)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8220468003505664827881118807390720380840718170674996934799174069714534055696220923057783023562001318787782729,609280570373671116626565941703363648565219325006992293577730892553103540078299504409266672547985941960877,67342073884717039171419160765909931151446492623983396516250484737621264506198215934143334858964152283294353955131,126335159303224140312271105448825491025665009808838637489158967313813285906628168428656957,4519250075101906404881985568731049588396256370337630454786105961197551838801433236094264608874889242143328203043850262957,15421505561960227979619476663539000761852466440150225655358526191510445566673998158260,551666269263601984892899967634025483459722899112807592175578150540321053366256073112415713611220105315008771048708537,551666268933338184190363077357550383589917529087312936116462715164983804006173999971009832721098979196555201200888295,38483182569354984680726810945467574615958237071056448287508347435517909079191582003539087450425755445875072670207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16446742525452152129577847442007900612783920714621610483715049324948373353796517838425709761427694865834207600671662046359481275993805215793668287289970526853776291816965395580082423481946321590737630891179080637655739303912523236179093406389096123075434303523210484478782420948541102296036788703384000371209474103941608483773860458472150593089641173746736386492573458500497683491407463245334538711426112876530968034616822143196550742088058139125666897893904604018561567382787011411079405641645085375467785289805977291879195434122055172989395400014517887789983032007450656156355621535781832730635947861848231558625313487519985015133795235467055099223096590398964504252926815932750228739375116812394664796500273747938342406728701890099378383303784527464644065511360117926394680601679399924394534132356380967465636949119444842633257428012482436245681630544962424615447274346284979210788591794878119086556453787274607326533757249319998403357489312300700571904821281199473337638790708846828432417485036742828441726786311393005725760533952298631677496659707539907260903166940114616657786252184327606692989321271902114738952272936271926421776119804266253215661566248869976620839264830509717756674919896591039311089563858311887829865698253242057474628462024709793587685858109325801790749383410529040893454886971044984461770028354718142350736097773461772449634578051962748824443458030116645826089931238309415372520967216120309183899645460691668781704974258727014707252720798293811171817633369226035552971086206687429632163218251546550546275105636454862439153926188404195092043946938862533039993893857250515244962552155598297205253625269310332115339132834621825787982444301076242325103937850384398483822967225791278902829230244002591404872311345364930959316989472615325003109906269180447896241602001629550247069450383677822365309749226968752934154076089742453136613916099429330212850509739572425801519905109316411253667172131937831898187247661681095894264996648601067961718840335944660425925968519604699174145554252634978435805464154353952493473751090196543649266245093454004566296234228002747402308162743718997227683593970457979993677282676837881303992842106713675433947004214647355966586764581226716794198378112214063135241332566260696164474127657841059067355273216517002266058056747313718448103012100592312402944512717620394848101478347674953591931428762068378077902474375316856080658591376417546821307757572957291852120790665543822044549000361047675216253615061076973080094977009411558035204184220042134197707324864470540066746383850811702059073606543447244128053827772833231513493124409069891375572447797064237268299539392728218522442201637827405410568717873473145853426062065669931446803862510212377789000385570185075890231239313008773760318702400067272948376194346923803766000579124325422846181692)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [186104251976621769466913340774120954419,45600675622578395650616,1383057094192898005207434021762363069700666,16414290442819995826457161944552381760980556347,107872582255899571949907744684937721758330525281917259015625279,36997254528935653899748888864332352,134831242885678234715287371766528706132179909974600,69453588510943373620175882856988981678666881553060224503689701848057885084702739648469920183679556169,168832402233265864471984451480504277698,3723878398533656491556548156138,36348544258338844324355649970379515,4753999269073784573876480514825,180786690887019920234345788377034660619,2983764625646537625490406682335682154568461,8478221253775324537201126154075732227026791042343586332762558314189705736862291236602288558676750,2548198542959277460316934557636408187165455,14274088619337375816012746043641595773485357843,1524566032030127224651589874875100800752442,8478221253777267206093351883146651688933614561250228739601610453710957549272030140887493767174994,3479275619725654016804185228305548730739825491,37484121499568750956658012177537877,168828669438000666394516100346337860440,20609394405906328288580967365745498,206045106079863440555609041424758807388,29856945022911246148011396324301661,319699942380678170810409314351883623264,20608711001338356902916441018506082,285800165773683075890510620397005118308,11330014615965239826388342536995014070739835750,30505942510100884899528680966232936,168826073289571400750814541487950699370,29857747258833801269723975709629291,2248360270018290800717692246894,92814542819519472741365887860827036677861326199669,2613537410436299155838422800463288764603254,20608968437255940721986828655663998,96422511390956380576578630703610777637170887360361627425086345,17841979199966738517244617991701190673005288330,92816594640555477961549135815860435347180467264396,789893213314726643400916019634371992471452259285683872988614106001,16815458853089688723569809985718076696085142422,59747663663664798018727646931464782674150501615252645571014017813446007706,1676259814372295597929842377841948439695405161499728795,1132574708316795968929658889488231364565917,25962722379003040868005932969008031,11330156173430609232314494967953964940029991848,108675414062252320082534905534981120040891573715432940756179882,1747832481102477681035248948348211104422828,126335341539640235991676924871603424682224013824019264273236783423885188761271597128588205,92815390247837017148503506105764683124850444245935,304411954229588241242359682841695067101,45676966701299251781500068820847607351629996104670,186104251986539797038605711113086737376,8544983082801533062410519524387049026020612970574680870877576444735244871849802139899685209480163,1882472719674194642315177805903482138993368580281423979509118508167555256682650612,15421601919975613067192903292594527848544130756280828591330582027247220813182047198201,1904778086091619910498370549847010716413257460518479853738287309891835384393997311]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 432455792481237706005152995419844616643647248022630379901746675623069101904982684858638584493473097680071870423680929146782756452156367764659648007653826864010752164523907981959021011687665732502641668242797559814145578669296389142096894330482230502864755062656333159861157572573886053641575044775670259996666249543868259003272024177887378720854965343220009581016487823798247782541035548776840842179359747924178593387079265094555610184921333863896700418151564195857266216467259779281168771392194604671291742435234050917862655974005259106459179151504168028347376837935172438666241726628030054382149889721483045418698966865635209830918720637939515411883685071746997305094724007105320283709286867290250417539922394865880382264710973100748284286727975287435456222567987388605934996730238830724844646865218812371671615067226907893945105290790862822283011447090200684261482997987338038890213803390288146943436325727007010954631941966707765256512129412096136192392655523434909422687328853279736713976340295245277450113837271911497710209659554070029259752987040773083021025498060623080457324220366750742388081227220258509829237596547187386018207142201401583787024594294065658875624811986456781120452785559841376512564131755433790026192311541758741526697438330289101788775006119699012310217620115892396998580348934436192632847814093494413982720564866192831656496852276185421114737725651519280004930272028145022685811823291560892600768299713710264975564535129358820955008831152263241568486696666257490517510858985180969446815472075307948152899055937081469516017934626188333670052045741252372157378029914780739256463380986160899325891964189228042528467177031300851751932545109227894918863632980296521664792622993724473666870111167994600676540099887290912450007355115999466270646004505851127166942099171562138480865868794157458970465822836208081201083794309277993144455245513831654048778582143844155831675472301516264575792309923968115601431349535658495962665344930683370491216321165143492601525916131476979809211745909140985748090916388869340625111984974167697003860801860118083083953411573550208611125092286072581224603577574199241157570334971116027261042667813470852835630937000964585736158081046873440892955815660883576007724386787306525166897181109034266175758981048193316289351160492954378467464849991614619792851423827518864712134680634657112669075061590416680585166769097855626934568877031785190642131290533586987551813984320190930305543867075175597152990625534085762058807432524747732578554768638517359375896470058392651240637859067893683547257997363001471655093151623359838061944202693667627925128122534576107523324235064966236070541372561932385146525815947633932592187998697475842548888001506097413584296604137084583559125423781219146728860047458857550357363993353445417497967606403003203695652247091655485868447004989527573372142521019762111754127485011385792623833825478635311339475783171225417804821005090450004402282264440442505186806213515439076538457293960241247608570952550393379240978301325247471838776460000152563500300717638470897614466780105642938453274232062548447280031340385953693)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1034939117892732830432699708840567609794881148069791089410013446365968727239939807836861733905,1592496034482283719337219415779863742901096435256728594,39025871806137618413308248242199653,568963797081648126644463478150660972510460236116618926760515031499401310446349005243713477827265021713743,146525977127231042538583808618966706179886974868826,6228684525283129231794944578135358731617441983559945952634,69453588535388801925472239014692697914548849838739330232736031299939352702660509835394899484854033806,8478221253777267346904676014741045078706207510178729672670506606275093547370443942499531897281936,9545873283791172610705332211064540573147962772,5392407333373128402999668197556296151407946487435883495159786832928184,46361402178367953044807148134607092185424440619103238562382438336916235981979191965202861760394036116877108590654445678861802,69453588510943374409525931647160403030709511087977157777514140909662945639190529636766414603309653496,229799776225232899211035432584736537795000654847574403143301894117923223608828,1034939117892732813243817368548172643599848577651837187501758469807601424220100130818505154045,690804603644619989611293759831551637766565603715969282468049014159675593402545057532228630427728572663745682767715838,1034939117892732813243817368548175254996779124900521346905063755982277548312810391586371378687]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 28961470155604604148714899724706259833243564273891356949838888613084254072586200104497855303452610248981453705514236196352591041151325249396011771006314916262127226600780973276164421224876928476444738080393693801581638525327349374645271342048370971282846634006520025819495803877393664601708351084829101598019988420000540712084122672513469616680373879822323290455767107914822670118803596222454184945894089828152250708159342692508557407331951065661363492790477428172119303388228347116287565976787190067878181993649677338617588251466152413910400433724163831665137119245190134657291048031706246288574992217935879740756635020534785951040429739162259035420966185395781184773481616049850814393227870563075375344336043784374415613412068955622571637437772237449708544790058492464740010606314762236245864196142323419684759540106379296637850630293327726649319617518244477252233661413123690146627537647262617906499256411568819027943822934337544402150491252082628803109565219353306266366683620679171414347076289679461781164960746287188741702287412471739328454177688254499644828079997220127561482999114443684885910144951026529937474191382247775031826380404263868130608822729413174835843242070498953123786914526002645472677480219567812620091240044011916873345974375985896419054520458693004753598780832301522399270871867760228218720560300101143411642985471830216457179879396319820392536789495095814323117840793289740928995552335705456837095351850629926550075051886508083534851090886514946438035833013032060810347356060870184816436434662451801460169109461773946237587387567888090619867582161876447605264721477573899362694492064268434708183346722690408494364247721733163223768831755507447064689335004790920109560567122375766812642479079885459991865616735495862430944477477908129145792694110107958425414280261825272101455936043399389389355441040411009958696585236340748627881718382561272276698677146622919688586771253450015955567921151301542888915740109347473431465819643326894810769386919068205175800731564421023389556434227069456445942286201277202412045323338343915658970507357950840483891195712342834410926275424611994237688342958951127892475806097972273538975690452983212231711052682380780571935634630372375009911437568578513375294889692362376046149906988522557318779320097101008525589222449850461290910812038473330511517294528670450557615311763335831367939048546592986994198623797143775027563658704687098853056692179248913220954994345154628078001669918731601828304076293374920053577835423552741845572713473913030379153757641271254617493041223584565727413331852562165258722018000078015628312918457053148559384901744734604367030793658365305759671801507210594447227595183492837343135788091916530388359617322346841295055228409958752177182070317091386175745304848216585749600449025437429057557277420808457171692257680177073620216932866012129598718739459395268301020546983672726813046481102692427007780620496850)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1034939117892732830432699708830693979334253846091676793226420519892141841248785773564577029935,249904843351555391123965975451655741235,13167656678890239139108759512824135390689579517708918169396,15745153735371900048732533245992720180065705785,20609424076561650341240891413372735,168831104119519360743647888509736722244,1529978646076055321957495859084146369470279,2248356640289046589891889733450,446099678294150901181554507,3169277632975053034082530238284,1486468365370321746775119793369729260953422,1034939117892732813243817368548175254996779121246365812926355729808467466332336923681094737744,4516306319640423952865722376018,26611640623527335993148084094541651,4753999269073694484289868013398,4575698425240308019120022462296,1481023850745505210664221135494759848353625,112692759038186976157081186305158918002445377819750362874650458,110356576607101797107680383093341082296983585300316,7441366580326738010618409996201788477101776130325249781166719811329885,581530805432814117352054622,2060145019191591904061881327455,8478221253777267287619126325316037802571322040539519783572598003822047025347303893748052647845728,2060145019929749903983484870497,13515079215516484965133611183680736567083769698,4415972265571236923769334239126186433024466787,4421878881678366561323925612962742702193758389076683844097415449943909,348930787247542048227791371861170954086,426761587546799704031469422,220665883638975654828929671084488695664,220665883629064880959728941110247464817,980554908393378670689491459956,696978715322154366013312344543984573587318,92810974248347523759699649386025763366454081724280,13045727514478422203016165872139997323583523030909687242617,8032388858218151860399957738626939,206045836910182513462446967124145250172,36541956938209240966662420811063165305217582473085,1069699889406013868998261841794,38944762046103104174287089580908419,168827534078627216128399052611515752324,36348613582981044413735236354482054,11329992833241945787864406443752662893932257159,4753995642296361760984998616968,15701532284777997408693951039669331935401222028,26936278010966315509361283783073677,20609434019986847785215778357649295,413056397061748884339456734204140276396070447631862982186086014894,38944762046103104174284890556080047,3169277634155644667994081370034,17841979215916095262810560152958046983281975220,1383075706873869063407804656958639217975225,1725642299476945756775521221357252782908120628587084174863259559632829,3288099321908715335158465961919,180786691213871151520742576019911253952,43162116570670403235581058788663235,12947516120026046677077149256520357755266402762425876422596,22717804196364962093129069918724037,25962722369331634527283676212895686,28558870798603771212500918690422728,134471353617587270001205919477421080737583247171530,903462355100236601343061936721494538136095802498515486730455883727,3169243775968500065764688535505,121319087369427323371008308165183199401885728612307,180786690857339587454879779502661607381,265864829109788672645582608886605029335,204715715527662235232439632857025093592,41216391921714895130745019278204889,418008983130426626439203162146124902154090874786815604953172058074,38944732330706457938608985564258270,364228998753262976376489969407509438432,278644593320595867425281739901218278747926050733860478624069801983688388485090,24015403004543045903271312713064419,196739779833703916455541632659324411876,24015403058946036005554925626204133,7401255761236838669217709631937540085706344043218784809294431405907946,4575714142751846661379248824299,36348613544294680118145767288315884,27098388747080072859314760584732653,6228714456837107865269747637016465564605525986262002900974,25962752060549764190503218990456816,290370052970161854091564477485846026588871671232438258,4991683760158820860556136325108,28502225811452361162832354720013255841776448675830,1017796326450663813898155357799849828476367701811503097,1532670932392497527519646111306931577832975992813002748,180788070724733333709302514495789768701,12132389472352689750822452431199270557972701183]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3574202043769247543954935060917883635364978722177349148167641024826330590288572466966771853012734244832586583587827242303693714816333090311456136169216757681010101155286089870588132679157049723757417927375728706426829497870032822077413517183948628581771733696661701148403368211535032943263136139936995992534573374569280657071101905696535889852995240390329822530123946153488627795571518693707308654371109484855514592819816072191441629725792908896385112187036505389316102418876053142465284527589028747716021721122730310946044353068338749823591025036422320281581470700489761852501621709197720786214027609127879202505712276873750677113918262852415753908729196773000399098102494998281204750032621505085696300152021211390179387815842702720002753008481250017593831872683254644806999485955230701530734659846827608047172935029980473614334701464890808249412716682288595567352469098347815566466767212072813232193114019543491752649534646192457078234641304117352470256708997944503827620684989670435711373787884084551474773660295835979999395167397591587152612082529019189865832910009295105938913349988078426480455171977380694282696147682926169555112111912557306745878171374452866761531366560746138375860577404931339498766676694461127625439574131103324010197028648873724305921160311131826138545910347267302248329292951775464536828177498020982416814569620783138440810137785831848432246478602871339433504035112565280846330188092373339152770676254189339734135638020047679790011675020600188966701874881899863279889271470976604848412102351404385928401464537362569080295690058111736623981496841418591793104414397246470973021491962995412355642731828127467447453225076334417917263398305976060955123934913198251224266806769950262056532417238641045963803068635881485560487678419147582855138142780668864781957034303897922392363556404619399444505747013359451530842736169208022592464673464202231585615460523192756563163504054107645679758337478425158209906704464367353017455992375591967081596865493359859238400433396111978969044182428007912353523125255987467589712886785427833750701997034362063346733634638705086912135259532562507708903745479356861146597475040142030545751509326964936555702593001785999704265631548061356141270443158596713358351984875312214574587114572117896485490532108635750352025645664753701188071881574428464908286565843998904853147843895989164144893905227756591913345990475075114752469285547922129780602115800928748884401123518130522248338510943718087001956045294220520651587669462208284993085030305158876314172321405724425136201736696969702379167347676673689135471963578466824559456472631899478033354322121633464682904340227585697273311695225192265365799991587963579248393515008811106744251377311861583655414727016974396388723509664122727067060237814382398918287736047000932661462717474767287703791128261937176591972003653442111746794699991784643452561020318433318714495083965377425241291609829497036197862648224909798323629190954635085291511879417634407179596232930337765498995715248500821376833603279287535360474486676058526221920289604269884914360244909452268487374588422455491483786864080826554984131980470166272625524073069434188731345610313330278985272110230176283122902410649248014831777900778644495518603899713855044532232575808827048994)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30505942506474107620833176582922243,22717804208456286324611615256256520,36186334459216355199008117359484948,212690516020817067208064954489512501273,36186334530543126292360011998666778,157122042251362606822808837668692957048938421461020,220665883688493256400344882080453664800,29856826167367962137818615896121377,342949585676100679564136958459262443554,17841979203952962171089765998240097505706287142,1677031148742571843706129654745170036006953,43162037342507888971223676182732845,200727544703063131495139386151300014129,1328608593064991692509823165238138918019129,252563705030939839641123597313348870202,2613538739745701888620100128507497334317116,15701532284778403165832002708422441333038653502,4575714141275981034693186756674,2177973983284185192088931761632634967269443,12132972043740226352335666283631421527484014662,3486156429272598746064541982792,285804628379181779452638539920052789322,29856974723800339790473561267019852,168822178918348088364852939138190680144,20608176126606247060095259744936017,20608176126606247060095260282724435,168825992140099338964572189810940452948,20608176067368439159115060080812117,168822178918348088364852939137652891734,168822178918348090873754257147663523927,1382991289699107560438237596411431503044696,168822178829158376949426142149308719193,1382991289699107596706012365003089274609754,14273859949587372981579964988536977922396037212,168822178829169257281802673811881074781,168822178829169257281802673811880157278,20608176126606099576227859172466783,168822178997576250731579361735975510112,20608176126606099486142670068523106,14273859949587210504378539278098041940365811811,168822178829169257429340588807640195172,168825992140099338816998237217774346341,168822178829158375473578510065982808166,168822178353779728981435571869367574631,20608176067367701181245925137555560,1383022527611693783589144779285969972240489,1383022527611862202671557532150815353217130,56249060128814157411831600179719363100333699531941514949435499,20608176126605804284194292234756204,6866340347755634449676504122953871362897675200646745268335,168822178997576250731687452526152818800,168822178918348087922131081369161080945,116931460707018428451869002229988062451187973365874,110354703344505121833579079453568902874601347096691,168822178829178930164063079147588329589,168822178997576250731579361735975510134,904025729798185958063194807965137242451791734156566648,1383022527611693783589144779285969972535417,168822178829158375916372436424165859450,1101573983068082950009949962369633535047991269375385723,56249060128814157411831600179719363100333699531941514949435517,168822178829212778758900767450355474559,1382991290348233836912996619863962148937857,311059554472669970953502654434776850563,1383022527611693805350990160007609935765636,186104252075671479867153090905823682693,307095643360067401065308296,2786753765714363610128110290869136480827960942238545741424733064323381538595119249,3644632099622890358545768161426,187093619676818545839800549486688065811837476675731,2983764625483357318853965476566567692902549,307100366303098983944167575,29856826167367962119804217386639513,1307705524235362103491457352333503247477071118604857828405319833854111,3169277632975053031883506983074,134472424053346829530912235396271729664673727684774,3169263123504034410500541161639,30505942508891959097928450569904296,310731423910927149884645545,25962603507745050016921226989838506,11330123517623202208156931598945993977303736491,38944762046103104120243892710252716,21696115886713367581569410883856090192613504910596813965336796,980516218044207988565208047837,3424150204695621532454420881064108136576206167633725568165817559916777,1034939616672985752487077775872339415597147967084264103799954089176611077876877251474104623356,168822178918348090873808300343191314686,28234342320872701009443107065667850,310731423478581585657078027,2613538739745424586424523699278138759323916,20609037850156662087422207643230477,307102136325647616044310798,74126245871195424227154250052533548157917263549555896987263249,2765983910492469977372519177191936145367314,1104567138421325703623003683000696409645272591610519828,168825992140099338964572189804229566742,307103908510236331661467927,307100366302907668382490904,1383022527611693784799251190521314410733850,6228445048006887791366633981708206486336053667324066111772,1034939117892495671045059344979947781619481328411082316011054481712610563581822660718052352285,126335341539611287969367595822747531935971841847055946777476021474948357773748563871899934,2177975977126149143183106119928233918472479,1481077686832242582297137764856648096293152,265866208135380777286110816674767184161,2177975979479423655979078262290652374507810,180795615781165130086607554010105553187,180795615781165135399702148816849510692,5159836853800137316764074811685,180795615781165130528878979239771382054,265866208145285504607391823870806204711,265866208145285501951060677256630772008,265866208145285504607427861463918190889,180795615781165130528878939657352782122,265866207828353509080889492815659671851,2177975978505689734060567851308713360498988,2177975977045296821475761882531316109943085,2177975977126485881012253902192330083410222,2177975977126485902772918997538023001301295,1481077684479304789194360003107633001406768,2177975976558271400560494183321110229557553,12132988410529731263944334136673013703769334066,4753995645838190659735422771507,2177975978505382722511054544020046353015092,1481077684479304745669488776206011840897333,44461547699371888759146344299929910,2177975977045296821475761522243345920303415,1481077684479304789191408884387797913084216,3486156429862948599618776080697,180795615781165130528878963847145595195,4753995642296253656997729050940,99393441059059558270625152654517589495311090590013,13756440312278683612924949500141469481392127378320999850302,116931460707019759465103073186242461055262417756479,1481077684479304769848891062580691320906049,957909106482239596032237279428649062292743148188508483,11329464629925234794331211850185091446995001668,3479275619725248328994404160306048305324990789,4460688102808745235149595802857950492928090438,760341120219373518709685990846736519116872301961748807,3479275611749555806009808925782865945187950920,10544766676114586899308474957326250924716620786220071919945,10544766676114587078988863859841422913843910680896625713482,110285932019071850749885490322448063737315348997152132089520460,107068475778495224133682119729212741186423972106151339510309198,658252848312149463256795434272008807544915342704485530182644932943,1592402863083816181447035896400412450199457459155837264,44174600891447914317840880881855567423629014928971806544657048207574442323,29856945013238511299404872304337238,6228819238102832830536412628365411306666885454911754379608,413056396939143254759479118157119551930970907047115341711701811545,134470283622834322939572093274542684106821267104090,110282352028676482365039390213537206240866393249881081021636955,506851563561863459750542385569008290795428885751933686323007824220,40641904107119963476604881577208444740759145829783553964014995625125978461,2177975977126178853743753803146270494695775,6780107180196403490594683448264354020689289575,22717804208451268557986801947681130,337644520323774535094610709665668276589,25962752094399687247799226938990960,70912369782674520672795664063962204208562488434187041088053617,168822178442911411219633093709824008562,307103908510306700405645683,1481077684479304748087930711245622452920695,319035328382785717596954472406549668216,1818544079132577003963809885253118594589049,28558900489820129916229593095512442,168822178918348087922131081365670863227,180784175838539060289296848475253907837,36997412994932236667391087615385982,2177975977045296821475761612308741397946752,121319355060043456867103959883122723962839407632772,20771703161649864030567636884464006,170161792894450532067801168813043425671,170161792854836449482557498496041034120,168832483729413119445693853415784784265,146161583097689033124605598588278099634549661639050,168832158973174973033452199710103118219,170161792617151962825190186850931646860,170161792300233266368111272671420817805,102052238062825338714268167713283300848436385192031986321367440,1383022527611693805352466043648694775161233,13535760970838431725154254105032012265166883244103342367127,334986064332213170847415194915335709080,2341268975356205881826843506517890649465241,168832483729413120331083497166985961882,319035328145086721173168404036713324955,40891873363218994112033059436667292,1383022527611693784798070598900594583511453,4536115777825301100790985236894,168822341306391234731265132677156348321,29856905399157844589162622336016805,310731422901973498257744294,402582038136814802204467627,2003751406560237351916406738908287734161902,69453588510927458608751625454188223155922010547533736026288551597429625684003266199197679836939264498,734705729022830703050347710123109363929685648913016012646130660454998037620719885227628523933937556365823]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2493854390580953149197106706335008532697487332339316424952191599388338940714089582203958398247234960891535193727997541101340283552404281761066767885666697554237511265334794875562237877739059061669173210524137316946474790362131232218071471257898753432850582131618943533114780633571237972298157160124031133652523960050774003509068937177181261649725107259615960525178745183886904742583021355984811468517379699938915706388225097042785307691576601563943490528392617839798731137975005246593727492351158829540822299366765947167817057995977186209819994314011641363559314880058024255530136900754876593662412243650230714224512280336148693732109883217015806487859562204674136499559659967321491038620986245290968540767760268265240005450927145965936426731851158331068413838741003912820511758870706564109721781822451036722254535184204251019314796039556198659351915959931118669700295953302334307215298997143190961095274655272336321867747215607875818205591335492168988877335470895600110065443489396627852038759873939650524090093538057100600231908419847435140421042282925416443426189748054193455689172035867740375867895108531081378633979639140596742183744568903836159406119319173159096076676173384785269906483543517249716020866850501501648131776659683659332865989989753529559121840048805337783829129245510379842033111526570341753681827005918081361280902269370397848213520974420794594816145865117130850188016518958748691111756547843513343424006497009838113878239710864134884055858114197569009017437678335268451082151808713885873968414619043088184631862803028774797820549165880645019119812686511600160250901312337182360240917140145018253936165457531556171932955021535860396295611064119661434482725697407278001929958075012613836198512519177873441404749533821457108238422910326499014702341214578835536728886823768841920677725216779931542931264662665727329389211017405361894380918415478370554881998751938640911977726542967485930103856837685579041566619700277040540817574480353967449635310072339103128769196538861297671793187618469553880911144654944426985689720636959358260839947264427017906643989782539562082591550046218873072167225553483215569435416712967133818545135853435866537027382367173015695485759497756864742589543435642750510837187606199808871186790289025841837912741884232629508053106686767308188234695682572890039734950416103506183106370556408800166989546761342963760469584221582053221223752107848234781784211448390006580646075766955717358155987563276730598321638745273008805192504896743248155131390302322856253697563074301211130238392410241374039114936920169184471154433864706154186660168131823993267256393606741323559641966103592715491293872527043851156492767584193387110238529908755044722855926001734093382046880334076155438030194713081014538284403687572078688731818301764095299916544957250705061767288964843214969241433950963556883273823415575309307291060504816775287957264355723628440740143519868080717985290800219001355807950593730838046757015545937911578923549372510239826349125155448063338309378350413861573400784194842573791539369072360140612899065991070014967290905526487212884937409156466379915389688097966299766404420821614021932731241145937565982213985019890226463609110674495444822742313047052450762156949440249538944554735308449417891798098633676664568738763272255277325920224962408896357478106755600726703974412118308100725965043805595596007663175776596750428220826185211384464878660835219502984044509043322250111659636019901047284504972345073988839544400315817637450728199811247314139627248140407384546172628705359431881523251302127045075179128259704633948737270280011357447795971989640753866627637604339163431061481211637716488037352732723850120114294678264186720158918814277112026426968586237531140640788729601064025704978824360539202547905722130535722729324541844998640673356284595263251925666717459268459581573)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1382991289699107591870308906391789776249349,1034939117892414145270617256457219702318940122390752314572261281335681258290581858443904262662,134834855764321989930417115990375580476169888309772,307095052920141854283801101,319035328145097603719424473507422937614,15701532284778403056886023629779492359094280719,200727545039833596032168967220389945872,168822178997587132539929613070588748307,29856974723799454148540271345181211,51024525230061848003846026288147918805014275591226283700363804,6228813244119153518723571763990166960690552828405149966877,20608176079459025755046030674502177,168825992159932977289641647120147554850,310731423910997518628823587,20608176126610970003109259564556836,20608176126610970003109259027685925,307100366303112178083701286,307099775971259828219552295,307100366302975838641857064,307099775863050291860349481,307099774854175805069992490,307104203189646202951803435,307104203622125908134863404,307104203478010720059007533,307104203621991767179371054,307102137442643678263648815,307102137334557287206756912,20608176126609789285381154980241969,168822178918339627212551459005925433906,20608195960244572039478378723549747,353595255054926325077339456348680692276,2983764625484199120498679054606510600364598,356918325044291887705864444377319973431,351601413061152224214249216136198595128,354259869052722055960056830256759284281,343626045086442728976826373774516527674,346284501078012560722633987895077216827,2744207168643302652970965173665825222959677,24978217690749282104798729103309200132855964222,168822179037201213796971707679280243263,1383022527774170997105294042026558568571456,170161792300235683924368378778368221761,760307502113160066226074689418498050457677654216778306,2765985240126242719469357084355943376757315,307104202613185450648379972,20608176079459025628921049973269061,22658951087114342696417313383865929538234884678,168832158656251441906094482933015257671,20608176126610527281251490535318088,29938074651652084873393535770960457,1383022527611693795679583603090576538346058,2902096847280285339062069531418030317347403,1383022527611862213554841639955647165375054,2744207168643302669898730769580003029819983,334986064332230093742854463468311814736,168822341306396070434471548997812527697,168822178442924711617564414644201726547,2896652329409956463497078617407724090106452,11329720546194995574215612685420878713369928277,168822178918339627212551459005925204566,20608176151999740110312221243646551,168822178918348092940258029337030992473,2613538739745424579162850989144065534468699,7441366580326688949806089581622424085497570080915163490940679200842332,307104203477876579103515229,13535766957514513614671322656525515148651715248865958306398,168822178918348092645074095360659202655,107871944737768456139605228221025066377728120091678588568445537,20608829785553541690190824626725475,11329464645880271367343191649681206351823446629,13045362351352871332846584870446295671272514674559022080614,2765985240126113960406054371378305211179623,760307501042462914639459527770323053570053829772288616,20609156686355804385855452085625449,319035328382785717596936458008040186477,1383074375049546552006281293523749727249006,2983764622400658860618617227624164947272303,107068475715638961001768912960405853060786906830977845694669424,28050422797302234518808649504086330171470428575939259927026945917722927729,20608176152003281885211757947167346,2765985240126193182518036399291826097791603,92810974183005333942904753695566376666061112189556,1383022527774171005567774797343361301062261,6228439051099045391908450788205169350808774122068548625014,332930306953100022435680286525493626439483996199429579705730131982726528606839,4152249781058665076662016800454262086392658036658685662762855798252152,2613538739745424577953925169529436359762553,2613538739745424579170968673429205325062778,168822178829193439488084274660925252219,1101573983068072052333496283645922953526166251266417276,417987085534133487847637211233862476339539454436782425505909547646,1034939117892732813243817368548175254996779125631718229478471600133235243398286859616898884223,168822178918339627212551434815595651712,92810974182997358250381769100331853483700975149697,2613538739745424582797893724418202457219714,319035328145090348983644942440251400835,20608176152002101293575647372780164,13069882297179592789748806809093413358381344824910690755205,340179903041304151626966588240861386819819450145468209953923646664979500868230,20608176137492630274954264406958727,168822341306362220511522323987220570760,6848609765053793631458411180821653763661236391450627236395156636082826,13535760970107591398607031988624113805542737071809115857547,168832158656258695018056092773062156940,3298179350409077466809254388365,2613538739745662274539876968908487766450830,1128512381247355248936324783853300980965450680656568976,760307502113160066226156353838544343637126606863049371,51023372733545067077726821124252029456413295524510847123694236,6155019952940095286957607216895117700734815765217694294686,8656295139486635824315876960932886255928038138935358104225,1383022527611693784798070598900599146914467,3424199579274867757207866161247903495221186879551498550370402603999913,23594858167529844208449983543747379276386771627,20609394405905148075365978385359532,2744205839009490293165354445438215123772078,904025729798185958063438612839115775388841441178886837,1383022527611862202673033379778500631995063,26936159154215434277492537510372024,168822341306396070434453512603163992761,2695205175657470093634663558421335995523771,25312290480581037828008196557739621921562612951298845356401342,20608354416571813961219041644520128,20608988302330026630411814737289921,168828832142977017508632364917365154498,20608988302327370299265200561857219,20608988302330026666449407849276100,168828832172687578894311466485787075269,168825992318389304531473313592840037063,20608671370334500128080759590757064,1287149617869164478341844928245829848423286092329394889,168830211683567894970363745396807181003,168828751290655310164394967999556625100,20608988302327813021100954393813710,3424271988306078258443363282604527941917507081332591616893175258948306,1383045793077655771786008547381577221350099,1287149617869344158730747443417818975713180768883188436,11419364598741304237115316649797668956407341781,11329720558159832536891081115285694593410835158,168828832479736607321509974706447983319,168823639380596201753711564577745150680,168828264265234394896695757793676239577,1383022529072274948903396352305044515988186,51025383667046394807761249068605551820996451053584843201323739,168830211376556345457056456729799697117,168823639380552676882484662956584641246,168831185417489813480774727335821189855,13462201168067369856668034848506476322915622875259474551520,1383045128463657861191380121408300921955041,168828751290655310164034680029366985442,168823639380596198802592844742656828131,16414731469372344476263522552994783884621390564,20608354416571371689793811978691301,168823639380576856284771037636064649958,20608354416576684784388618722648807,11330145273093103136264099255681224092866683625,20608354416571813961203649018733290,168823639380555095324419702567196664556,168828751290655310164124745424844628717,168828832172687578156315582953941377774,10544329658623602165290113877465517444591418186081229087471,168828832172687577565857524239651218162,28051905757290352006469492772621681179792625538177084867474280746498663155,229799003175722169552807838132234338981854355814274171311475067448206851318522,168828832142977016623008327265543496443,47487439170819685450393060874523982772806423077483629575836871137548477182,6899668139525509952323568405189599459252406319682393742683298239317614498594378157642085915280835816328373010,8141376650546379177017126190791409834591580829625416590102,168822178918348094415889457843326427928,2608793975180567887190905646108924934543815559039745325328845540588958317983933209,1383022527611782966049514387902368578315036,168826154864909335930858261658084975389,15745153741353426029747729712585247139928580896,168828832162799773877705534324527866657,1383003253805517209358668761623269954724642,6228579739997784180156987010081272452332300251826401420067,51024010311547693052283555491220096632499927066404573434454824,307098003750571934491222825,20608661482532877578846217941033770,11329720558159832536898331718183812847806685995,11329720558159832774584029810344158707678225198,307096824131748540686213945,168826154864891199238668045544936481594,168823639380556299527746704954421027645,12489800359626816159376453652197155524783121214,168829724915638504922364432193813881663,5001584849780512965636925629250,28558593474646200765710439046488899,5397725662351834653604645380933,307092986236221281773495112,20608651522178586121360400470975307,21410109355996627612303875006970015903188394829,1383022527611693805352466151735085832643406,20608829785553541257845260398928719,8478221253775324537201126154075732227026791042343586332539314471486293100855516143081943063438160,20608176152002101293591040535339858,29856974738307892275594310773416787,760353179079839590730985147735482601306974061554770773,1382991289698840155716722011783749943370582,5486522385928107492499169877054231715665519448,340179903391916768877726629616198555150704763754858236080797256790856373674855,28049164674798940213129929643540359936777093573489912445085476535259041539341016376173,56249060128814157411749919782126396228865743360987670797099887,43161997724797493052821381491860337,1764101557988574506334463242517676162130802,2744207168643302669898730985779173422670707,27098418457642048744128284333646709,1383057094111788195597219964451046793159542,11329731466472138997302189308285356158696596343,10544670871756491291553764929689359621268031874631002727288,1677031148742571843706129690780564124738425,168830211366652825142773414531143574394,36997413005813306931700097079223163,168823639380556299970540613720418296702,168822178829158375916372436422018376575,1101573983068072052333983130801053974207271497984942977,20609037816302606725262097200194436,11329720553507697266520115930607478364233835398,1383022527611782966049514261783986825896839,707617985767389480947080210051015745560012561178855097486914626442,168823639380596201754216011719965549452,168822178759844615819835263152668582797,307098003750571934491091855,30923247887503053276599055783610117627719776167663486164784816307143025562,168826154864909334602512438811173594012,168823071473116417699436231612844254109,51026070266942644126766716308067411241365398476937360478315422,168822341306391234731048953297972798367,6228439048539856234840736164900355426563493060235902428065,26936040320434881524086893888021411,26106495774431579867711672745482009811614557271867224408387016720221867777163200504743,1383023196039002638778025487835888169001899,229802646825900400874894117778247203579344577493158641632053344561735577740209,3424304892169702180050950616059591570468125597968354271609662547960756,6228813244119153518723571763792069954642533452227322684342,1137491847307127220128697395330153242758312934004433848,92815613549338165932276914228732748514691194495929,20608661482529335803984065707123642,51428246223546227970495092621072840860278514224696099272795078,1383022527774170949956301633336081159857096,496993401694581466598937964389612001542409205867354724868857275338,2613538739745424582797893850521191046849483,11182374607736154216639841230944723188028430322590350255053,13471033123108535380075571222359480815063409614,51026364464182315431990224132543056605298163369920080342262738,168825018584463759538679341934191616980,1496454774608204464511978438566686694120560096914635101026192076153813,5122807850630279740665035954141941659711666026833386669104553192924119,1104567138421325741509977192480702995143510701151200217,2003751408508319224902395935815890644542426,92816371774674915973463726443154018558982397830126,6752628889272586431985223812707998003347070096058422306365680062724286541776193674104840241263589219280987119,2727365079750083904210327846355332850880053826294079196465044519299026056424563701,175400803762217923307365703612866031278184200446969,6228777325157851435479874467961139685420061691693875799034,16718699344929580911852858615800561323570588217207646207037370182867640817274412182706097597810329350676635810271787967914902524088394751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 341690427218848404144409451057668855922364120144677866203057428093762029853706316117836718313739042311231544654820928390097999016196465885065234428694434971604288407428396787326560069367197288046784674057457091552661221751520888551695358812626765965891235017761165792262523624496060560042890372484933743108084881280058830330926712089704028439263710163571824221627014837181878636293946916105074455454493122935097748617490249652712916161885156573844591466071678223338456936560462168420500682888099469631181666684866548097843714662352430185289217165346435784282556894797550471575985058137798034430011790080449692221979230019887339973745911247245079809127776556370712705609881631146357942171562549214561351452108624856085662367499237159149603527724085508883514929517820812374728913711464026730616543640369153877019579559008524777098621683585391337721954650090870374400177576464549925530847490260088537088057897184146615383640817005763663651003625973706460328051307933890123697148563575979492847964660512265576275498798911350437259753416023063859675355701142737451409331162439766744828049900536296325251392138977767052493420837518650934013694482322584246135073769096757982058671204540346994505506586058552170135750961428123401969570380580270270102967392815574648189909922359859631266504146746636581497631736067763901271075078065012768864041456789288856891584597183739686527614313817800419902956464148698671477955048411974582160281941156022019217473530001190175387289771001182617854031326380137867353698557294240733490986034341759671842904303675838145225565609819312338180639278959557436352328428870226946027267842777479135091661427886918663058256745825150250036251516429939977200812284019846540408271048014893328955221084293395414987299011740155766389012771102501249811719286806264822054581121850868687743626259704125413937718202656898942914177426348220189216323869397347786400485360897744991004177936873060137776643272486289661796661683163940776245535391740699096671672596013327161013319526660886969527213478280915560897423205313872170992896127071436550008081420904198639084218944479578164347959522717990118456124172622235582402865534314316520469314016009947841383039045131383609228967330568720831430869194732807981151709456145300858803793033864903581144837746698931588592027077591795723345164897235101325731502474971466515859062500039783384533637723746310194360572485774061868418387027273233912229999938200651385026674395361143178335271545670253931200812196659867800114900095264617796202257843243824059663565698792366346502449407489709879707413507534530545075442885761703489650015452398091823761411814523431280641174253670307098038816470526650569751684795495302243029136334277015330728340283501693445394651342878744475354653717789226270986668739403788946688976288811082243575696619180223214968883079906452625200583959830639884785215411148340555226104592107885934559287074849099513125295272944945764741265873441535867912684510147865189478699178886518446982434422266977042097201241062338821056877509975141433255873532866433870877860591704514292918634650783508105601703567967442359959547267148058311256950817229564243609902669681424640073799260015513871875443043498664560624932632855708344362344368162753340287979131661144744975557173840708730501145404318009014129089298750640682612154370025009332574482578087940467201866521832906474036325975959930866270191206234647501750271722052434448815397447539602105751797348500627132603772027616310054825096748656945210561324788482439721404773728748262780076499025535597751353565103425334517407873740931781498299672816701672893718486317645203902064742090722739292697943911794108410559806199643980041922075072733025351738685504347405857977265916344181559928658674525107879514285431959180528668366596151207645853779696327748572501851280920609638652945928590929193837598183524550961819073058489113481054775769765269583386716816574694551170902047576748885377911688674405858894108395413589444315031563196797332547280436525404518179455351152497411699086095260700343834050495723774862288537849447638276896673346849803678428332186557746044)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [610545025103565217545004081,6228579739997427351900255285095303805701315674735047189554,658902057888150384533251124,20608176126606247006052059116119093,168822178442907784442174249822299890743,168822178997587132539929606473518982200,3644632099623214617723770676281,3288105365504759704776342021178,26936753379943024444913925890679867,29856945022911246148009196495610940,289792312425955232285892479781638382655,289792312425955231400448764243579905088,204721720061820352868215542090207732801,1677080330746432269039729000787013244953666,1677080330746432293219573756853074242184259,319035328382785718925210223259301061701,24502874150370311997626827445576774,334986064332230098318223524869328217159,3307912409380132901136410027081,13738642069478586845172271741345897167610061898,134469480354989264200866245562246454287862090998859,13462201181586750585711464608929853990276369039981756720204,506866428351887826740968847706384272673155283735963617433548334157,3089879209055302469239281806364699941596962620283138942034,1882535148345477231403372540974503607215372104099591565787464355341444718211310676,137757859038983795036172458966467404883216027460693,102052238062825704089677492462670935140119649056269513354814550,1383048449667200116451419514073081434088535,842244645938172601601998096336621027740768964610573761126394890556939511980230360383858972419713059103833,21371240244679212185802602531358240446827859849944665812544545511714976823903776777306,20609146777992850488116908047246427,1383072381613111878198735697980936736777309,255896997364638281365175107796013786206,168830211366652825142845472125181502559,2341311511787895842881568415421790850327673,1383003253805507340901335606369778986624122,3773548325494663492370518090877,307103758846492568337294472,307090920200847634854847634,1104567138421325741509977014193156755422928708737016983,1882430197407301783285924334606382912119921791952430788902296378743326600775967899,5796994130139423978203385275177081431909977840545270100808672622716135,332930307586680164088174785932047467148444070511330095416673710478473325290728,307088558873510811219010793,307088558873506413172499690,307100366086776668247303403,303084592264996000708870578924295562476,303084592264996000708834550127276598509,307100366339009033705825518,307100366086776668247500015,307098890167064992061596913,307100366339132179008136434,303084592264995999233095024230512469235,303084592106530002798009432010026919156,307072276311779123768197954269482525941,4892646137836059539611004151030,4734189810446059357409242490103,4734189810298395324030925645048,307103908150027526307325177,307103908005903542138447098,307103908005907940184958204,307098890167084796155798781,307101546462207011358778622,307103908294173500708758783,307103908294169102662247680,307101251638697344618472706,307102432374433250105828611,307098594983146421737497860,307100956454758970200171781,307102432590553255661479175,2989209138729742545417362954835951184258312,3054543353178562730402330879462850680857865,2744207168643302652970964867293506674369802,760349891013496713360023312976620463778192585855870219,3424271985694607768107229631048295902440268005450940375130103750337805,303084592264995998936866233137473266959,92815613549351459591379160254450576494909769360656,2482868979834847246261727100362982156412178,307072276311779122291449586858930349331,168828832341063142338777450707891528980,303084592433371562825387193423324521749,168826235994547749209194130202132227350,307098003750571933954221335,168830779789156774627119493291257898266,168829968304583974101743376722014184731,168831104119526616954788625499365319964,168822341306381569671180878708278076701,307072276183024896315923021374716912927,51025383631119395291377620311257265877276760726763624964039969,1034939117892732813243817368548172643599848577651837187501759849110494513445869220186141336866,168830374032016304810516399943858791715,11329992833241945589760149939976652328700192036,303084592096632517961978266944335521062,1383074375049269231674602753784011968226599,307072276311782751577665624770953356585,2482868978536693780494587172627104613541163,110282352028676482365039360300795876361356567712636662498731309,13462201163316374383738492896858586757819609701578172802351,1383023860653188704165529812345554406778160,168826154864885156086120146227679470898,2613538739745424579170967214258515662480691,92816237932106723717680947267029097960464590316852,303084592264995991410576636665466725688,20608661482528893082126295604143418,319035328382785717596089706510765466939,2613538739745424582797893724240081035142460,334986064332230092562046549021969098045,2744207168643302669898730769415075747079487,2744207168643302652970965029544040075633984,2744205839009490293164173691560367239734593,28051636129847491555174590626103621558396653882239988580650099746873550146,993820391510964594947815011965779575516186785317561667,92816550180642486717926116196022581757012422927684,340179903391916768876941985905290470296774489712364419116697021970108709119301,30923247834846505413543305942846964801855401443654693191441259822793729350,303084592265006881778162103817177670983,28049164674798940213129929643540359925084991211969539780617489009499769315452919489864,51428246223546227970495083314204765070505642084871904912090442,1383057091596769389026163477521774577919309,1751977272985679548096046139920314091842395545142136636554551524943494792093043524227842975054,750436457287105245001270064412609136975904803936359491283998680399,8478221253774656678056896565086271656192298443464501745994305671682679270607486525962686480622932,303084592264996000707753664211979511125,1383023860653337279945590879503030972556630,1034939118803395951561929772135916722007978435965274751635597046399131120835050195079563584865,126335341561875035972129766795717950467485844608451839004259871108340272833016152489207138,110354703344505121833757359745663355884479228192100,5124713645955437737777627456638342951541133784854597972201216374645923467764886675277650709967475861536819639108791444851,28052081005175229034246486114265694617284252568581225310417162280072652150,40640906745433086439048219952826080080908789657272726004671959746621220224,51026364365391015550446110563228143147556115320045386655180162,824295518710028449363743597227534250626599111897097820733354918663287832035033446775117288646066758067702,875470297838186294810176134619428497108695136258613467929740191223,1383023196039002587997385679870465451238904,8184179708133369346261206730612823624633214775800063974756411708437800242356936167813170184398660475110532607]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 86611716775373637009684933656614268135691647052023877258792673222630056682690296449894237506081015157300191848502473948537008121640557321090542328117035858135678461514887182391887199967625808688890344765798455663970126111092259573399335619801076681808994800780727563245107141440419609877377398150416228126480230225185283210676688158848782780053812909464068862744723336148620491044329906487544277558232847017730630589758650017302570773631697666588933057481632976349511307293041425706306497801176267316318365646691104021153428288305773218089209192124060272887105938235872883589787333128880154091035654736911770110390208853411159932938766760242325216909406353439269108627013484171274858647484187343636698641064856779077768961012871846307211429846635915417438077195893919666715809445421769464478040966744275703321950524849523341301470164012072931952568034136778632017885413834993734473461596038136065122072718651820550790478122916169011794102335211067384933482316895480432503599456951585088284456657821858255954188972894711947480092315049466400334817201559552114395458397274841507616790349962545197766083515415375337320322181471166600698961476334679894592324036887278635003761456588196508484296237782337042628443145288040204808254938937753785427970880852637766139544124631532493894841859875312908956758651724896620799438832672601760000861003564252447982770251192878518952766201297798032322255021816992253933946943961639113642251761020906854606891803175855629719277889670635604272274466499235086147173671071186296462705474336388214281746595050323254171259159012294563936643349562168228433662287610178364376963547308672758542935233250069211464391857311260384992753580110939201961742604353529308854585158014047374312458601775400347651898472238827767641595100709168700875674384425161706354560035571125122824081578552410739771042739338546476204435113580066499805521078883375048518864758597410487372763129324076864795090509465171362553460030278316347940911065731994527254179870160948754634453560531156867261701377813213796881904117058091948498876573187531168619979691339751695433215062959846994397457036346607882013757648959410133333809555017947890573564415823913618623889168724797869201006663343645883610528296930795837412593619120597245903126122459866362790547319926582134469721928290529905290331607786152250160634087107769627129399799857567728808802109469168939344260107853112934115518169400422593208415192789763673263253304882831120402545955867200967189865032820265382307506865143083878738401468009558587175883778568942325941050840246936012636292192302712986123258429776058249269239035346752171925956949075197794821909327358581153398011384958490987863513027942767342627213630605182755502199283473913226978884613865588819428216223537790833075741827896271290897741291236922528178493521569241236195013384495596984278341659499649538405504241540039707180884171669119233594196568568991881188661911838092011324445962408621065503814400578899604107450143029790950516962014340727216978669871598525874689762442000312002322227127804517589210501645985989549152923884248059580442939959854767446442913324197115746260701412946487585762862431521608480133256892141065768571005031975079711177613106131572741532498010309063915919814683928286292024485125270112220089761727219220294451779266733147037234785417135809840108288601986187851750310906308969513623964747727408058671580685843921718341334588987870964385316448743899858141012041371823815872713764282826489856088)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15421794635108936412945110932912048364751915420908119235983331809274426942449406912074,921584598894499080551413397543375315951905485439753527695280842482,30841751207374640689096528953671755782264056248107571574252528073161092043782752184124,100622011561272323177813163867435533118063220105103463208090948525157480335485915626411987451366189002,1496454774608204464511978438566686694120649229806684705997785888040908,183030372356143232747024659388520278709030083947767589371841346418748963240729683725232092,58751817153662338065080016034310132640021679287212870750644557939705948127,170161792854836449482503426709183735776,100622011561282769697722607082887059419257684407112204432931435103195158408368385996982835488426665975,1434226518317560789922058504609878283323030162226973661608311165650491692306316206737746667515,1383022527774170949955858911482713667020796,477699795109170444946714342399993113207997646711939783166338838209002662602751]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 493504047207062173332700709657900750896338292187951496582749551358715414364280083069763294631159406901648675140505768915192176852962066929899276719757233803149164592575371214069423994726352682396317101705661674996239783490209455873753644400651003503926868134424675042436381370936131868164765005933691337429203213656004335156843033923579739234578457038478795611969897199941875785341890251046147623319992689850236039492958735507371478695592438692775811575769031164973481678962494087249259469869282248249744102994805674549584718709738830238862156848829740294108915142099344813574787006728506790435325698684477688555836110840568734246870897485862989550874273997052087337318137438751930881710698810103312020235110548421117722106584176531739603395983973845439792327800939333012466543363310640481780136471938335036965118188818725032108936595598724580714928512375565521249831875920143838748118823251610928554536462683137775003060836107793396106719656100232944779443448393130185239849472422108046533505750031382298866718534860390271812817990986198650659744862595424057903002190534156819941678867288289929457274664167374289278812794856348935181225085049653858930636315920674367210493337290933941141220196810911735867851270434152231575196707212359287425087383801497927411793715554156469244832452801342145870421563878238752283180577244902586875484365505891782326560865394275715432559154352933814654878780865797046125057986354367829774926708876055126330905514541220168394789261480486440062063423331344742936556845365857328109350537034302111215231486308068810272974514782054810400778915042467725872106580552539358779996756540031024533091276666791734769349374747487902269644586409538738334064135527142052325840613595911498493706542232000998452573499536586072990004221419039139311648227529427883733282398440551218486022473834211395101055723639325549714475117555568753889316859472498611993174942991480029262571340780285933904354333964780996177996503757378825734630187320114950721642310895738040711707212837649443253344295179079485857659214553325134499363772844314779064236217685791297407642043379861016453148160909480396627240946911410532032841744183874718970509366077062499955245668496218895633469759222726058315670219467575243529935714888411564105007257032094455704105727045499261828473996058134382291706977330333010388547905487300932150319068441920383093584386750141986775827433764608257972085639571091912503340268321949315248194972619767392961083457249148769234027633871860619259558019406950386271910894028920496924392321809849925577968968118590708734075367795451297461537137013108928625745315428332586477109143030888229795432444887903398409307842473828449147375052395361883924737132598952802961336319104895827766739939784373584439482446710877426930863473940010136721117998069762365759974155983171065061768843857760012)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [412537369988975387016357692390441806230817934353351406930589673980752057084287,6975479207894658006315962807937176843772503935425702889005677432283971648779871072111282059077190081974689404415860210031452220750250062076314304709034644711830,829425898587217866230428185337499953485845796376169266578950760872,2817373615748598812495948135259205131942825198748647729457856728313843066501212056349944888985969535701383505227551439778915380144566,100622011561272323177813159343975669077901986070461444427488754061227119913505499566420928855403506104,2727365079750083902564220491093133217913155953081364636649846224456138849467345340,19311102254584505124714181668841919,55659861753552707794215994692938489701233693551314610005614956766439451076,100622011561272323177813159343975669077901986070461444427488650612063938051281414771508881424130353605,92816461004877634754087838947492289977173240981964,5219673234992006049022904141312453987666300043529796355257182509471336303225291387035446637099150136884592335736633715786824357273425547448714170561008833218651639698196614717779335780113897147418560195635292671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 28674422032528943441938964073043833380789694742189567887141173480180175612672823983779599340153646932079850117483368554185533624269417843700315139596069202162424068317046509071717768135248569320884316660979754012738943172877250535866862958122068439771582744046174101271728372313605811263683834509782040466701653125721737599005921292701636984445000641775022279867775480798489309934729091839512856337570358801100420066815440929862697805696610197699952510461305478259506489880414097675122382269192770888757640490504985366717566768574129019936440687464064283442630594588354522029402292391612740601866990127148061638015491098940835854709890282832271812037902025012397645561239302008097601816831839381761337140035784625392483595666169595114347438173134207886305884277533621395019008938129490918281582146039072436744029820991386208071688357018159722974454431485359197830508097831445743832956661390709342079223458408904682580486660142938139801587694019797340424942800944963375469422953723275986789313872851503324302545385924420213851047276211612649546040977727457402956313407544281231399617073609959738327851284653963688727931815334446118228304142954226705962053564988597007405449964696811559403681913837270921862176703582143632338102179401682651681934528921673842927462933441788811527056953429203647557657760658010639044328274278698493689240998865455987324289275645147701141861512510087645660238195635776616406295128817673795120353828301534202950161634832625079187420991994871143497374653790918232387069642407552151305113855510394085131693635975752046145043537329516092250163560815448114574761885123022928916473305317860492537033513584201099926715967177106034608640732230822505439137296466737042241298188880696278993987489109146253967862993123747656869503057305824613994250242291050387852197730238079610623824239994457414314121915203710890526399414048794032851260737229759070714043169874062660470397987262938185955743121024347005389208457260360924323919065141473630909015870432536782906001114574941968709186793163422950049001903724596206669773934403042339937442300025470947923369464233255424241646182144739002013683508240862750508201829744393296623186862695650357115943583904858579481798541664888828530592433881387157124227601479290753037949742611992063006889005795207318373445399859823518552041870925602598959699168719530602390359602138135726241359283017357481454031387800214305239788575071639400474051728426078773459456523659844612217445284548783869284183365935736946176961904874425467521910269855836699616413079150729811554169323500552453257875365918479120727732703302446613033764867552040590113971935740694506451982183748280602010823811195313763749352644404429042456689582988455431653899173910975467764563353178135954672772379886356321580383440215718397309851990469883938741039750054609493308898354180904666475939197)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1034939117892414145270617256480257770531280441122113269433925440098717368888589383551810644685,1034939117892414145270617256480257770531280441122113269446553106058674069681175550624473918163,52790892414577162175742260520430475244184523623371377122221065510440118996,15421794641440101289138437906912060002625834553337901921253529065966688172372199221978,142239728630731616223476653243098213148,20608641630756975307936956538170165,168822178918348095005860958455621495661,1034939117892414145270617256480257770531286431086975310790320110746263051175363586102986386349,1034939117892414145270617256480257770531280441122113269438577738083964574443752708262791850928,1034939117892488260351348156743440873943696308412919683442711141237797870744033118749655673799,51024525230061848003846037586748043206335417026353459712076746,1383024525267097464940637680831698698021839,8478221264221176587504635476476613011890586024432357345987209666548440982009401605036405646535651,568952038906675866623874173411031688943990279439832603187167517076923116840670486085093559991895351995391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 682355058673569124213238551913004161393513529788917533375814788251398255667777541098091881759123676164780384683102870125432892264890315737030108856669856166095707074755267090445765958661079901776440418321925685329950461879524344705386108064218126951523226496127230281647634962504367793536779861370946241478824948020905850180800338455946749613088181051743739674288268008302459748383742336425560832413101578467491203349394060152604189732759179355010968086201288299639616578019697411012993685449109430603398593192200969349733253205145217074160249883899459381893241512377761274365810045415788731903511613130992815364910558153465347970502352992542526025950840439689341793412327411544164590095318855503534154705859444755456526713348108618742444663894784064452125982296089927943404230428747644071988321803923550044397883213837861232352376057057782256361269040879399996037806668104619446530509391800243847075257916570540004704389656684776454663016608683039743852384469667602611068862467240554145375154052937831562225077366372073800062915454198960676575708801904463926996861137508143350449561569791372217899002303812580837354442495836666011831967555934599988635601317432939497012294626686466102607319385551593140768706703978515025825049372262348193063267242144214642389820654339955545343176965964356919555396124990813627720566796551374103737988705812982177510919866854904062849913523204495152910101997560409175551156218573606895231042283879877509831360645612399177467192893159874946198482644834044015740876345912938592400829149046440987127303869816131406961686463335133095893963416462299621229737940699083864574529180308974081881501202357684113401778401547084953952192425701385150587141211921300712105729398190593816152350716042414573160303221341018347555070178590690040936739578875784599066265343397979021734284571278899369893297074014466703524227217957142158932150399970072109003542613126833273070279469037921156801383764522001613781702719806143616180731514976980250607877013446396174648870409750389840658224093509701598606763456591419264555121701588045773831353137557305570415475171493141183358486198103628249023937295972809901282802386706259985370750158132321088255573357080133833388189948232801602920506690276104035609717286969136722819300662620398862093750824219467701713535706116078822800905984377011086711395623035840532684560771119238683789716268579206106524858882646820882168091746654859977712162947913756531778055613357271080562757096832473566784171202602885799037712301673571137886899877617448066151496337391693572184039185199111965326920032675216133635493333666891864739629408545860834126030634481845890800311161582123038567666404629526323540918961790964747857255704611644853844292111535795502284409254071718900438996290673180389760996235852436578162493771020794930091213198112998449230145512047379629)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126335341539601336092604645566437716129306694472914217459790160010542235105048922916236597,1383074371317177106747285430602230406786523,1034939117892414145270617256480257770531280441122113269446551726755780981340886220985346403835,1034939117892488260351348156743440873943696308412919683442709761934904782403743789110528159229,134834855764321989930417115990375580476169888312830,170161792854836448301677585820697636351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18904742792180302201558588207150121862142610412166721955960178486271576068909703667773023540689144662160849182522710238913638008080847854553976586534581471909930549229073887442723165221437417889853477316648705744633530687981946763471003503226519571154933508947287389905814732649304854323364506698656396452738560829902522876145963033070770944005423384136047087176722957101323012695261350569701924984536110698389450963631330599131457788348813817570145994697642436385193402697147935825819680840859921571738715141000770796597814456923692324546107366823219424651499643265033554477132284863687531983393399187149578272068430399128806567296173281662840103680248588285877639188538390353564686050707490697640060759813699221138007134436793202533666050070564343009132213225044855479938321411115802583339922758474809748203583843263189713588722742672601749256458617344921390651587653809823113762886804991528974631162564170195371239987135212194822983812103109230127432724647762174397134181601460834364356607721466992290420155554067450816282905196703837784010447708726443476163020052974922966335585450378524719696019941907585232426289784531436614766687126780662822732932313268645694048151869662863947315140276366406044697540308698942284351512767703692401211710115779939885201395491987410386337087172457128823816506263395996897896019792259077076655149566163494582289540821825714334876581350686955870064707629906902553662054660171184053992163480775008872959242262489445727254435424893452421944934777441087541665999776057656774894268431651957548264469850777811234343494234427179433455328536088518362139081463978513377421913540674538990011646714003478260984285689266284792035341845473679503279788893047024088535800625669367386392209451207651023833893341307667797149321326831908302626423196076078129874695418366156231920909014485774606178791787358889359237187094267216264595047641278524300223169270653788565609568649413373836484071188849771888779006809604434517549603612502601920389616528866188057061183744246303697199304161751578903963310815336383605080062301691894926242255675203208993315516586754147982741172549599015556773522906752880726553085709649230697775448065848867896267636459552767101160128244177650149716620062723459343686635947126653790067620447933601798666067861258801122413858450557178837627336985144251778710651426209633333753937647469501840576463054567591796665677352335548491022708202539039827040011581572908965404253230548790088200357699733522589778001034557002314428191474956084960728243288805777070722837967116920178580050183436677712747385862349424686324674383104668124780405574514317929709684447422558440826983321028137077886163105189379720772734763136060795822346763873390723381695637512936443635951054033971394688986299633288152739940113982747306389604061942200275042052991838478237222216997539148)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15421794621533366222241778023246791519690758602650661310841169081720338053705999953601,126335341539601336092604645563625451943227072004312082186945119305009248554508432405802833,15421794621533366222241778022903497551663460938026377301047340613327387602212230377435,1499384813923721360829668631314865951985823964810133392537092656593295756003196045374758432733,12282960395663125387916645427731381878667894469588108740239170932857412391272312267309015147589615,69453588510921987506642096659640719265899555409836018323020216789287187694915149420461462838835261439]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 39163964824676668303562605095263054661440649493097624597798973096142092208037807455475232116283856647064833180087947919370520086825005427635165031325122860730998370456463991985389440288302287193574342788432101510247747999114618213258386488160375155137842058351140206977209670527364530578325788681696707754349894612680886270546354756071761797974079776905695100944042762321492214113540871901994679911278131947405170156892315968258538164857748398272994889499826646829501261546996826815803816773264276495245422469869468639172696584379339700982093672009377027379119116970815603365706016972477257371723207753458317544180618496208956506347912028833134744265532166429711785852323434845219364812162196518295345796116483394431787453243938554514330748516278379919875365147263241780979038315050978789517167780482230602739336393337915015722309376094270659277604901911229650375997160597661873822055620497099394056168716228313002362321891669244746772902764002948552137854212504205510756340493004970082326898631059590774601515060066492034036820691601287393749699584841936354748161550623388256389060739757839298644731914417612025165591568492428465408370656562229476552604964881478497382178045224653602994326661234228766175921127583451613309370415549265052076835988032134819909129644772480312757634218827567082691612816969151693520512609976807385979522761210216257856174966095383032435692299299956681466637760605820601712139789116485601019794643948603285699738834756764943470761016094719302302385533417200431082682385677140584519689184946320905061765347424385981413145142132688484198627446150215156868857130001817473170197378928067001128698014134635418165919620310832256830163959545016681211958007195147983466869476609786775197108515573179006041885856244900327821775535490669699542021771821294382232570888397008330124294747683530868680097092247556926564729327590481068504265287440897563385796229116267324453351256924244535076816385080808694512078845086328715854663450707415774540722712193480257108499950194501478873284249817965271773659385838181733137424943495228988707728284859628123310381388556034916546709655944913183919692444388148955146315770027010375190689158308941587757894938870592315851924572072649744631159378325010179785515658912607510675211641918957463802925285723328121479988542984792898673140931613768427009986425647365989498315636703358517314539717757465931817928396345996192124164129472766564698885929059036306869805413159467681118247289265379762580721275931783405476212918131638362021066585028345252828209367136079317484391503177669269593376588286958959164400496286077728541020864634427255843408038109359954048912433734623431563817893094189694571593191810747136653726479495485663637100393813481628932501580825454884434743876321622172090751191961868015944800183767045418926694978781996630259728596512494543281733359599583828431815774096963591757634764318559550648766525243740)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1882543288761397243925998293811462103474543571536422594421812397330880873793433625]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 26 s16 12288 (Replay.Compact.unpack 26 12288 4381627142164133256459784057214047946623946521104268898837342586513552128186114047895347489455588398934867507136804188525998140660320893158966)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090599845865852269834756201295386783824328373515529224200 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12313
  rw [show get s17 12313 = 32566525313674753300090599845865852269834756201295386783824328373515529224200 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090599845865852269834756201295386783824328373515529224200)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b49 : f 49 = true)
    (b52 : f 52 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090599845865852269834756201295386783824328373515529224200 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090599845865852269834756201295386783824328373515529224200 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=55 ∨ z.val=99 ∨ z.val=104 ∨ z.val=113 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b27,b49,b52,b56,b61,b63,b65,b76,b77,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = false := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b27 b49 b52 b56 b61 b63 b65 b76 b77 b86 b91 b113 b125 b127
