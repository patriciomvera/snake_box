import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4399639))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 12644987756547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39034206347267))) (.fork (.fork (leaf 40133852209159) (leaf 40133852209157)) (.fork (leaf 653673446877058981934644903940) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 42334217674757) (.fork (leaf 43432789794823) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 48933971894293) (leaf 4227349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 48929945346069) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4342041) (.fork (leaf 85216110813211) (leaf 85216110829595)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)) (.fork (leaf 4342047) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 54428308889603) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724199943) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4374827)) (.fork (leaf 95111849812011) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 61027123585067)) (.fork (leaf 96214717030447) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 62126769446957)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 767558489956262898957153517590) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 4276535)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)))) (.fork (.fork (leaf 4227397) (leaf 4309317)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 43435608825863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (leaf 48934106505287))) (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 40136939708425) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 51132727140365)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4243795)) (.fork (leaf 4342099) (.fork (leaf 64327135043605) (leaf 841863304062557166928214507588)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 4211031) (leaf 4342103)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909905947)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 51133398294605))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 52232909938767) (leaf 866625127531766708720460480542)) (.fork (leaf 866625127531766708720460546126) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4366867) (leaf 124802288099427)) (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 124802288083011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66527500755017)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 70926621089897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4211055) (leaf 4309359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084202545)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 67627952005219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 24] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4211063)) (.fork (leaf 4358519) (leaf 66528440295513))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 87420906365063))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 4456847)))) (.fork (.fork (leaf 4505999) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1005271995260933923337441165334)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 4473239) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 141302345244833)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 99517413531813)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 4456871) (leaf 101716168335497)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 103915459813421)))) (.fork (.fork (leaf 131403384971431) (leaf 105015105872015)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 140203773124783) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714710)) (.fork (leaf 4522423) (.fork (leaf 101717107974313) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136901614280873) (.fork (leaf 1089462195056333739223231430712) (leaf 4424121)))) (.fork (.fork (leaf 4571577) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4587975))) (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 123709622460617) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 140203773386959)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556881)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 120410953392339) (leaf 121510330785989))) (.fork (.fork (leaf 134705007206597) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 135804116164807) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 123710025179351) (.fork (leaf 140204310257879) (leaf 4522455)))) (.fork (.fork (leaf 4587991) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 141303956119769))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 141304358772959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 141302345490653)) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 128108474425541) (leaf 128108608643239)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 4530727) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 140204310421687)) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (.fork (leaf 140204310192311) (leaf 136905775554777)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358953199) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (leaf 141304359002337))) (.fork (.fork (leaf 141304358772929) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 138000454344751) (leaf 100617461096501))))) (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11677319179) (leaf 12080021515)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13422362635))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 117659421818926)))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 105565330604086) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13422362691)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 113263120072776) (leaf 116561655005256)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3596427) (leaf 3678219)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3940363) (leaf 3940491))) (.fork (.fork (leaf 18858770448) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (.fork (leaf 28522446864) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 31072583696) (leaf 31609454608)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 34293809168)) (.fork (leaf 2302099) (leaf 2482323))) (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2728083))))) (.fork (.fork (.fork (leaf 2744467) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392))))) (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 29327818776) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (leaf 32280608792)) (.fork (leaf 34293874712) (.fork (leaf 2465827) (leaf 2531363)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 62 1 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695331) (leaf 3022883))) (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 25569853480) (leaf 26912030760))) (.fork (.fork (leaf 28925296680) (leaf 30133256232)) (.fork (leaf 32280739880) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25569951796) (leaf 26912129076))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 20201259062) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 22348742710) (leaf 24764661814)))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 18859163712)) (.fork (leaf 20738211904) (leaf 20872429632))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 23019913280) (leaf 24764743744))))) (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28925493312)))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 32280936512) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3596483) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3793091) (.fork (leaf 3940419) (leaf 3940547)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (.fork (leaf 25570115656) (leaf 26912292936)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30133567566) (leaf 30670438478)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 25301778516))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 32281100372) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 32281116758)))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 8471527) (.fork (leaf 47111585806) (leaf 71949181631)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩,⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),⟨(missingC h 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47245819920) (leaf 74499629761)) (.fork (leaf 47380054034) (leaf 77050077891))) (.fork (.fork (leaf 9700477) (leaf 47648522262)) (.fork (leaf 82016740039) (.fork (leaf 10306759) (leaf 10601707))))) (.fork (.fork (.fork (leaf 48051224604) (leaf 89399616205)) (.fork (leaf 11207989) (.fork (leaf 11502937) (leaf 48453926946)))) (.fork (.fork (leaf 96782492371) (leaf 48588161060)) (.fork (leaf 12109219) (.fork (leaf 99332940501) (leaf 12404167)))))) :=
  ⟨⟨⟨⟨(missingC h 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide))⟩,⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),(missingC h 10 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(missingC h 17 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12420553) (leaf 12699115)) (.fork (leaf 12715501) (leaf 48990863402))) (.fork (.fork (leaf 12994063) (leaf 106715816667)) (.fork (leaf 13289011) (.fork (leaf 13321783) (leaf 13583959))))) (.fork (.fork (.fork (leaf 13616731) (leaf 13878907)) (.fork (leaf 13911679) (.fork (leaf 14173855) (leaf 14206627)))) (.fork (.fork (leaf 14468803) (leaf 14501575)) (.fork (leaf 14763751) (.fork (leaf 14796523) (leaf 15058699)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),(missingC h 20 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15091471) (leaf 50064736314)) (.fork (leaf 125911294699) (leaf 126179762923))) (.fork (.fork (leaf 50198970428) (leaf 128461742829)) (.fork (leaf 128730211053) (.fork (leaf 15976315) (leaf 16009087))))) (.fork (.fork (.fork (leaf 16271263) (leaf 16304035)) (.fork (leaf 50601672770) (.fork (leaf 135844618995) (leaf 136113087219)))) (.fork (.fork (leaf 50735906884) (leaf 138395067125)) (.fork (leaf 138663535349) (.fork (leaf 17188879) (leaf 17221651)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),(missingC h 28 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩⟩,⟨⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩,⟨(missingC h 32 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩⟩⟩,⟨⟨(missingC h 33 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17483827) (leaf 17516599)) (.fork (leaf 17778775) (leaf 17811547))) (.fork (.fork (leaf 18073723) (leaf 18106495)) (.fork (leaf 18368671) (.fork (leaf 18401443) (leaf 18663619))))) (.fork (.fork (.fork (leaf 18696391) (leaf 51675545682)) (.fork (leaf 155442799363) (.fork (leaf 18991339) (leaf 19269901)))) (.fork (.fork (leaf 19286287) (leaf 19564849)) (.fork (leaf 19581235) (.fork (leaf 19859797) (leaf 19876183)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(missingC h 40 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52212482138) (leaf 20171131)) (.fork (leaf 165241889547) (leaf 165376123659))) (.fork (.fork (leaf 52346716252) (leaf 20466079)) (.fork (leaf 20482465) (.fork (leaf 167792337677) (leaf 52480950366))))) (.fork (.fork (.fork (leaf 20777413) (leaf 170208551695)) (.fork (leaf 21072361) (.fork (leaf 21367309) (leaf 52883652708)))) (.fork (.fork (leaf 21662257) (leaf 177591427861)) (.fork (leaf 53017886822) (.fork (leaf 180007641879) (leaf 180141875991)))))) :=
  ⟨⟨⟨⟨(missingC h 44 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩⟩,⟨⟨(missingC h 45 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide)),(missingC h 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),(missingC h 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide))⟩,⟨(missingC h 50 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22268539) (leaf 22284925)) (.fork (leaf 53286355050) (leaf 22579873))) (.fork (.fork (leaf 184974304027) (leaf 22874821)) (.fork (leaf 23169769) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 25250791) (leaf 25545739)) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide))⟩,⟨(missingC h 52 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide))⟩,⟨(missingC h 63 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4399639))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 12644987756547)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39034206347267))) (.fork (.fork (leaf 40133852209159) (leaf 40133852209157)) (.fork (leaf 653673446877058981934644903940) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 42334217674757) (.fork (leaf 43432789794823) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 48933971894293) (leaf 4227349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 48929945346069) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4342041) (.fork (leaf 85216110813211) (leaf 85216110829595)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)) (.fork (leaf 4342047) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 54428308889603) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724199943) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4374827)) (.fork (leaf 95111849812011) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 61027123585067)) (.fork (leaf 96214717030447) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 62126769446957)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 767558489956262898957153517590) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)))) (.fork (.fork (leaf 4227397) (leaf 4309317)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (leaf 48934106505287))) (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 40136939708425) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 51132727140365)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4243795)) (.fork (leaf 4342099) (.fork (leaf 64327135043605) (leaf 841863304062557166928214507588)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 4211031) (leaf 4342103)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909905947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 51133398294605))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 52232909938767) (leaf 866625127531766708720460480542)) (.fork (leaf 866625127531766708720460546126) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4366867) (leaf 124802288099427)) (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 124802288083011)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66527500755017)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 70926621089897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856929839) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4211055) (leaf 4309359)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084202545)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65428660084791)))))) (.fork (.fork (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4211063)) (.fork (leaf 4358519) (leaf 66528440295513))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 87420906365063))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 4456847)))) (.fork (.fork (leaf 4505999) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1005271995260933923337441165334)))))) (.fork (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 4473239) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 141302345244833)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 4456871) (leaf 101716168335497)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 103915459813421)))) (.fork (.fork (leaf 131403384971431) (leaf 105015105872015)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 140203773124783) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714710)) (.fork (leaf 4522423) (.fork (leaf 101717107974313) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136901614280873) (.fork (leaf 1089462195056333739223231430712) (leaf 4424121)))) (.fork (.fork (leaf 4571577) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 140200686117051) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4587975))) (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 123709622460617) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 140203773386959)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 120410953392339) (leaf 121510330785989))) (.fork (.fork (leaf 134705007206597) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 135804116164807) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 123710025179351) (.fork (leaf 140204310257879) (leaf 4522455)))) (.fork (.fork (leaf 4587991) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 141303956119769))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 141304358772959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 141302345490653)) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 128108474425541) (leaf 128108608643239)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 4530727) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 140204310421687)) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (.fork (leaf 140204310192311) (leaf 136905775554777)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 141304358953199) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (leaf 141304359002337))) (.fork (.fork (leaf 141304358772929) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 138000454344751) (leaf 100617461096501))))) (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11677319179) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13422362635))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 117659421818926)))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 113261777895476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 105565330604086) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13422362691)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 113263120072776) (leaf 116561655005256)))))) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 2531339))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3596427) (leaf 3678219)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3940363) (leaf 3940491))) (.fork (.fork (leaf 18858770448) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (.fork (leaf 28522446864) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 31072583696) (leaf 31609454608)))))) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 34293809168)) (.fork (leaf 2302099) (leaf 2482323))) (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2728083))))) (.fork (.fork (.fork (leaf 2744467) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392))))) (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 29327818776) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (leaf 32280608792)) (.fork (leaf 34293874712) (.fork (leaf 2465827) (leaf 2531363)))))) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695331) (leaf 3022883))) (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 25569853480) (leaf 26912030760))) (.fork (.fork (leaf 28925296680) (leaf 30133256232)) (.fork (leaf 32280739880) (.fork (leaf 21543370798) (leaf 22080241710))))) (.fork (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324)))))) (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25569951796) (leaf 26912129076))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 20201259062) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 22348742710) (leaf 24764661814)))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 18859163712)) (.fork (leaf 20738211904) (leaf 20872429632))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 23019913280) (leaf 24764743744))))) (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28925493312)))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 32280936512) (leaf 2629699)))))) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3596483) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3793091) (.fork (leaf 3940419) (leaf 3940547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (.fork (leaf 25570115656) (leaf 26912292936)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30133567566) (leaf 30670438478)))))) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 25301778516))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 32281100372) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 32281116758)))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 8471527) (.fork (leaf 47111585806) (leaf 71949181631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47245819920) (leaf 74499629761)) (.fork (leaf 47380054034) (leaf 77050077891))) (.fork (.fork (leaf 9700477) (leaf 47648522262)) (.fork (leaf 82016740039) (.fork (leaf 10306759) (leaf 10601707))))) (.fork (.fork (.fork (leaf 48051224604) (leaf 89399616205)) (.fork (leaf 11207989) (.fork (leaf 11502937) (leaf 48453926946)))) (.fork (.fork (leaf 96782492371) (leaf 48588161060)) (.fork (leaf 12109219) (.fork (leaf 99332940501) (leaf 12404167)))))) (.fork (.fork (.fork (.fork (leaf 12420553) (leaf 12699115)) (.fork (leaf 12715501) (leaf 48990863402))) (.fork (.fork (leaf 12994063) (leaf 106715816667)) (.fork (leaf 13289011) (.fork (leaf 13321783) (leaf 13583959))))) (.fork (.fork (.fork (leaf 13616731) (leaf 13878907)) (.fork (leaf 13911679) (.fork (leaf 14173855) (leaf 14206627)))) (.fork (.fork (leaf 14468803) (leaf 14501575)) (.fork (leaf 14763751) (.fork (leaf 14796523) (leaf 15058699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15091471) (leaf 50064736314)) (.fork (leaf 125911294699) (leaf 126179762923))) (.fork (.fork (leaf 50198970428) (leaf 128461742829)) (.fork (leaf 128730211053) (.fork (leaf 15976315) (leaf 16009087))))) (.fork (.fork (.fork (leaf 16271263) (leaf 16304035)) (.fork (leaf 50601672770) (.fork (leaf 135844618995) (leaf 136113087219)))) (.fork (.fork (leaf 50735906884) (leaf 138395067125)) (.fork (leaf 138663535349) (.fork (leaf 17188879) (leaf 17221651)))))) (.fork (.fork (.fork (.fork (leaf 17483827) (leaf 17516599)) (.fork (leaf 17778775) (leaf 17811547))) (.fork (.fork (leaf 18073723) (leaf 18106495)) (.fork (leaf 18368671) (.fork (leaf 18401443) (leaf 18663619))))) (.fork (.fork (.fork (leaf 18696391) (leaf 51675545682)) (.fork (leaf 155442799363) (.fork (leaf 18991339) (leaf 19269901)))) (.fork (.fork (leaf 19286287) (leaf 19564849)) (.fork (leaf 19581235) (.fork (leaf 19859797) (leaf 19876183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52212482138) (leaf 20171131)) (.fork (leaf 165241889547) (leaf 165376123659))) (.fork (.fork (leaf 52346716252) (leaf 20466079)) (.fork (leaf 20482465) (.fork (leaf 167792337677) (leaf 52480950366))))) (.fork (.fork (.fork (leaf 20777413) (leaf 170208551695)) (.fork (leaf 21072361) (.fork (leaf 21367309) (leaf 52883652708)))) (.fork (.fork (leaf 21662257) (leaf 177591427861)) (.fork (leaf 53017886822) (.fork (leaf 180007641879) (leaf 180141875991)))))) (.fork (.fork (.fork (.fork (leaf 22268539) (leaf 22284925)) (.fork (leaf 53286355050) (leaf 22579873))) (.fork (.fork (leaf 184974304027) (leaf 22874821)) (.fork (leaf 23169769) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 25250791) (leaf 25545739)) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159004980933183323050757386932224,43893531317140859200334999466348546,29856974738307892275596510602104836,249914984625692740376979467474434691081,2436488464164506157716462047245,26611551472501694385986224773140502,20690494333762205640413192758431770,186104251986542214890497141950568992809,186104251986539797038821883895200616490,837276962859,204715715923834479875035254791665913902,26611551468874179003327384360587311,2795589178279578608743152335584827031729545696354209435699,43567507215594198805125342282715189,5002604276566349812019849568969274570713955427343873642555,252573765135816230549585931142220648508,2069084283749178021665724448001423702396990,42512821916204311943080085215842367,38944762048520955777485351886524484,206045106109574001498458168018311352392,32886730854116157514563312765433374896712696565837,29856974738307891843248747082846289,25151990491887668129870123727786067,2177945403340812686520137377560824216293460,30402882598573660672095,204715716399240931661029344854877540499,419654085315607855887274433153839523662693935274062233320333676692,4753999269073820604872522731669,3169205089899514502266808701080,281811994949073091083036218040371122329,281811264752620426047860531181550571674,34400878286054996355003299541553308,233349987627792913343975581,139864739998,285804709201814690946484862031746240673,140940972194,145237708963,110339657893,3644650234838908657026756776102,249067055363634347733618855,281815159004971260743622292214492958890,232136190930925952229445803,3644650234838908665822849798316,252573765135816230549585931148931764397,319035490701483669729178003869753413806,24989711405599679413259709092335792,42269670743487100654289191162679474,29856974738307892383682901658996915,2951377208353343733151826251956,129667010742,139865002167,149533528248,212692057483959033993285391561339703481,291121621541477460303176515835970392251,140938743996,3347527697054309484932488564925,129667797183,281811264772426257750606996552715342017,142013272258,3644632100508856551023087980741,285803329829589708031888176537700602055,285803329829589708179498157924395978952,1287211731688800043706501192404475069912759643485245642,15578396065443909484708332898619596,3288099320137791868688260272333,3288099321908733349556975440078,3723878398533872701730916634833,3268289863133344097525284802770,28337441763843861024980,212692057929625910616795628322530791650,996467079515227683972526184061653845971193,89890915124020689208164389324157502170939748520211,19959772940111325255201796774367516,163509973147561488850522944444506804516,212692057483959033993285395959386706220,3437806266905214356142013614178916042320444668295738817100628364792118,3437806271526191151206728573161812534912692353030766354830362680758585,3169281252668872079474821173562,76005935831181260494370959355347610832476928741700,220668398984603230484223859161219600741,165507141793112999298809487906740375937,19797345269583599251689457998795181,28162508938494345492161570964729913791841077317944296281771252543547511226,763345602120944742923959987643750768652287165116453315,230707273547678211152654447648917970469130384555170789693038416426181963059689,3624840776063483376198047175158,28162508977988062884845513629018306942032517645894871788700967572532892154,64283775097532186425476949115598002176411199529633479092867583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46387901764601710282740516222286177316970765065578969736043147761183644423848368210633786505528066573893874178970094408046645034547254631104964857200078894048299307736224602729615794984333576838217156001020876158938146044675695884389737536141671793787833703017927188049820849109201348800451552015132240084462491788360882312590312691322770961018614453694967506492118852370303471249702385368467844441621936969597240411408279439741618284579500684053332367527860143837857057749068967826718474871042203916225592688518591242834035746033729014489905653213768164722853449895699406889629415637535298797147909997784084529621594671628434532914561180892575854424558174663321429107097398242983230882625271611759122669220923966079263035784891033205125778882282493423405124823177532073696935631644174927376871642110210623097926490701985923665543681111854349518955105144248233416889658173040161134659217984298679363630836193658723376055999326552283312428662006360154302185071291683456277740329242344368335599600261840075072579141757198826237628085731916835765566570047084228006506396333461260607546621524085298745940068128962531683449736343424239601105479260325375113470885409761003119732714712307316749777981815024621603634976672810636780336475538889720917063512985874349339514883359419598449567365977679460245215481501399509270449329394412691799657104193738514981200997458906012464251793573443007186169491769778592022402082872469301963371892400224221920043689657678012687968038326434635422878233151656940215188056709712662297876060431572312876191771788575148471255770154277922244687798343455640432691240420178045606100412342118495164524674029572115245217475370625139214674655939815167334105873703922563258581355770047513136518709156824725992379798395766173969265874482489722157794693186545730016873023009176051154194759042499114720911922455255731550010501319958168756557060871145264716773126652558585048994541830704867583179005741768621928616906963704753153722527997181637524640413202472326714993687826143859981145106987105654784528755430813392608965280912025573360358652236650209020387511838714081114728105708255340954399060279516426529962591328221452437975587973924872436384722472444809113622498243435936530069170356236197446011453154469278836077413984134549197681696224450894189601095038769351511609226476514239323620695359619318289583498685635952481378300928984403785145475720941810277176031115839060110797409557562609138697614635544790456959992333435983357200188400701107648345860604076348136825226645451871520934783229335370341886155507770058477379555441600040245734802014334972368307852285830509634488488334397936143770268511209120838877009353893789118707012621023298800556911471874944184821729229518579420894046126303871209917101065543730744461242753951926849542061169134974069307716189005136444910814796267411133091268584577604757320947726350574913379063390590820124015661626927191581445004398702509492014734991448011340704373227303465170377618734945592056777878594174483998633092701644113842150424811909191485957498652264744569579785709052214768918196259315830779156281358330713289918389782959409960174578374077760814438443635618620055807550086083647967377721775100106442211709738105731566626366717478669294511883814234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862476112590165051119559366939251390,281815159004983351034998308820271502036,34401264525765547754731697400451886,265862476172014914599720371987679810404,26936109646286007343011323707790181,43162096766047774152942870219264870,186104251986539797038821883895201076071,285804709201814690946484862032551547753,43242750948432238402841872903017323,30830530399284353119650688324735855,111011485878788073378998657711651759334516255325945915681942727757519905147087888297475663343315424112,5232180467372119047291086967866598649914441027830565204253064007651133687341355890,112105111241179579584114872941388946205834556028202744027503047013365315431987354471600763623333532531,105543359066830542353899348121279825241209187749969059229670356955836654030818228611272712724068537204,265862476172014914599720371986606068598,285803329829594543882776625237187826552,297767842154862020708585894520412967802,38944762048520955705410162441327484,21073691118512177469749611908524019450550685503995664875449367903375223997041747512489136279577687595910582307250368422187902,2341300877963929563555027474510490168103808,10544766670267242479508822560052658959946198951089966420866,22717804197572706780649241734026115,25962752089563983969351706162402184,314022468306305668797338186331449771856942420437742768835645269644952989790674745664434959637381280633755145221542794,2341300878207387803441047987334787848639374,38332820800092042390476488383534357965665526264930312484164669528960140932782507445914780419509856491622266672016,36348603640774365979220955191317394,25962752089563983807211123655054228,4536095224758220198756466627477,281815158995077412869076037362729096086,41657524977320113908159717963498964063937754141594,285803329997958016003047179914728379291,42594189297145527381072347183256477,2572472059162728839972117169862904114219460371010866848010631162702000599053337135381773659170571878653718303389736080298,4575714140242945341170752361387,249914984625687903935524994637622907821,38944762012252738377101318684677038,1094463082572514689482526185143396926755766,1263261748353746178682265322539703973188536,29856974723800339286011030179058617,212692057454238801643915383324452230075,308309292158608256831067068,44542568424457712653901311507502014,212692057454248473050364196373801210816,45676208416060176035548359264218801572232045073351,41945152189828673927506035142104008,285803329997958016003047171118635357129,8163031092798012209123097386789317244099498960,220668399459952862018772237913366631381,13551206772312997001505098325918296925665814026175172001896470789231003893466244941223061052560342,204715715923870748239973569215937516504,30830976061325863755319075577107419,34400779250852148744550678072136669,150108592584284410312989080998801360560280014904418262621845433061439446389505513046951793705913258975,30830530399284353119650679734309857,38944762048520955687408959950427107,3704068939758483449699226031076,249905249039370008780885810517409272807,29856974723799453788243500499112936,2572472059162728839972117169862903616774807155460116625714017196835223833395740571601428354183166804407509151527869715440,32453915510862602248068972507796465,952905618907029292435490987557516206674934,308309292158608258978550775,87700134713198781948849450117197178253696285021176,256314707251160942759384057,314022468086109634115448002821618196172199685401514170638010094946912492005638756173054977031162791407143711924130813,220668398984603231369667579098398331903]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7866912706223445548079029513980772598598596696024777987658923275557909592371973910267588333075096029779869014481315937102715322609535512127430223642337551381176776633634562201723402939087631727354011467188731023425901172772454970907945097207991942588196519137862145567353554362926291714337542590377824651741230503075524595252302587780431069018137429081915114814388204209768400436520593697982285470426767463737734127500509793226653500373673188422869708932455030584115170405611107947509514488529545826864518437764050067257545767781353673331775033183183096631091849018980426487526471718372673942129339571484749973044017591331266677775785657196445512328779550678993957343583813692266950123051172177325243482253478355628783765186100108612844122693960222809861713945125255591931537283532326933768983646184439766149453694055630712635141895344088522746019162657106340936449570123523639956974328083580829224035826142422126726687381690788960714746774375211677432270777374533150299805704733193011822702694473649061947861933848049966035691998298218297152734633631754359325723467172108040899429450394558470790068334308454182979477504692661491013142479388804648303777467040573573949546694775150225846810818325174724400883001509396656364579716239250684224406685733049302396626651851084187140423920785505928728714168282373002740974562563141936674056184533800689647384279959845401879467668253934510016080488243831516001573494042128801776801925594077557836191147520902070839763546086343517643736414572119266327006700162372911957415233987690976844759345399098189508852909550248693199054613468146393247207064557663103665148645209221021505537100139228157411251225285105395493362776648036901040567052551559555117451195356154990165601672220615316019706499328157673776038912243206242747525561121178644631011031970423033885742103727453469225673740421241317714909481166053885744219615840305836106359683757644185718535812514440221454769576209766255181963407368426441837922332950120174382772247607759128779176972222605813140217032687282459210437213463280759923178583764230525719085423170488952837854907127336580236382031980660437490772581241764182010853322914023144470770874108970080338757583027026542232928813285614038178909969659770876816869686833987857423149497487862065638364356814362508397012241013919639366055444153490563727362409768348124081510745417284864828069366854249149802713315395450685585843933152067868259166785673430240959158992171221765427535667073912689951193902681711246256410100083195545619922349220935452559671669505541562501989606482820963376716505289577314748154286789874873169131889850894824932472287255621439142473717983199129572346425845114953615910887868413738909206724207259056746891131213581969611811851282416703396775130671480513909068993310981696029299255326588100677397903679687649871031912174701253668749382412333468912860854705671001199941915934091149546059308658391335883260030807230709316634609452072189429027162304460181452767542781500282207172442631924380545857807274736820097609857778954425928208876097925829135350984361476)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [265862475865002157194043504385235358726,25962752089563983933327306921513993,30506011845625926320801136804271118,149014967221892905807900848023998806746169290174525703892187925996533272293476823175997548485597565971,101031470082918010186275373268492620820,5689198197835882395929906014647923065459270314049028232224,34401264537855543892709526683784228,6779657420543018,406458569777,445116814388,455856722997,464447706166,484851291191,493442274360,533175571516,572908868672,583647597633,592238580802,611568292931,612642165828,631971877958,650764653639,651301590088,670631302217,700161627213,739896104018,759225816147,798422176853,827416745046,42837340469862738669863241236419675,43486615319706200879726026239841374,149835186243686535279540536359167914758176728711110658555847589973937004668176589147206365926981211235,150928811606078041241726787472726725440853313426557264774060475277141981167776277108818122515492738148,45434994447018386152554990564086886,52284005576271795303,42374876924675167336,49653582334344369257,138791064682,138791326827,138792375404,138791588973,138791851118,138791982191,138792637552,138793161841,138793423986,41944676733798531495709248820712563,41944914447302065171209562179834996,139867362421,139865789558,139865986167,42269195287456958222492404841288825,145238496378,145238627451,145238758524,147921341859501398388616578771683739194926845473525050185419662455029493390306137123728280528890205309,147921341859501399845714596910439996063492705459079097673975040693328295793877135214385791897086039166,146312959104,149014967221892904350802829885242549877603430188971656403632547758234469889905825085340037117401732225,2273827090666626,23313237554093560963,37870727537732228228,45005300166602593414,45041333361668068487,45041333362205004936,46987046731440395401,48320354115847918731,3245141924431784232539526284,140938810509,140939400334,142013011087,142013142160,142013207697,142014387346,142014452883,42918232394773811676058716882441364,143085311125,143087342742,143086883991,143085180056,143086752922,143087015067,143087211676,143087277213,43242988661935772078342186262140062,144160363679,5318318563466990818758951769248,147384997025,147386045602,147384407204,147387094181,148457952422,148458738855,148459787432,148457886890,151202217946675916275175332112360171242956599619864868840058318364644422889105201008563550294424786091,149531694252,149534315693,150607008943,150605436080,150606222513,150606746803,153389468671458928199547834339477792608309769050758081276484088971054375888304576931787063471447839924,153389468671458929656645852478234049476875629036312128765039467209353178291875575022444574839643673781,1342060401407554349974361271,71886982523772378978852760599369491334990524243959526254941214964924594794600322929848,24646544937964147897,27313001374957049018,36537499319772714171,2493098273020409781902447804,43243662144843195269887642525177021,8762595218031459531729811590747326,42269611266746657269405941041075391,120968510211652629891471774231115994304,42270799756893072633023721590887617,44217594224227918884573400583509186,44542112777886345611356556604085443,44866631331544772338139712624661700,45191149885203199064922868645237957,45515668438861625791706024665814214,25979773156997534919,29294747940331787464,33871042882779813065,35204271100739327179,2314155410628328609527174348,25963197756440607443559670334100685,13551206772312997238647297083941865153139191323968007285393399384462879046275376989429150555149518,26936753373896771997326899487872207,37159692081219339868212979138925776,3169281252668908119266956416209,3169281252668872081673844430034,4437086614293784211702045218003,4437010451524426632295009490132,4437086614293820249297304687829,3723878398533908730527935632598,3723878398533872701730916668631,3723878398533908756916214699224,3723869935610413541557664486617,3763492480381300689683561190618,3723878398533908756920510715099,2614616411532981747643557483740,3466384448821147227393929188573,3466384448821147227396078245086,3644650234838872628229737813215,216680227991626147812073671582868935904,4753961791930654664802058638561,4753999269073784576075503768802,4516285764802221305012859180259,4516285765982939033117443495140,4516285765982939033116906624229,3941811461496542637806823085286,3941850147122770305940413682919,3307908780684068547398021354728,2733473164185317259833700914409,4357848780225334956892925727978,3723878398533908756920509666539,3248480404358026903089242707180,3248480404358026903088705836269,3347527697054273456135469602030,5051104882929962842485103203567,4516285765982812925730270483696,4516285765982939033117445461233,4575694797429831507103957062898,4575714142308998702820923479283,215350837716757361801984392577199215861,3288099321908733349558586053878,3288099321908679299764377228535,4753999269073820613670764811512,4753999269073820613670763238649,4575714142308998702819847902458,4753999269073820613668615755003,4833217762395335503453115127036,4714380351523042100809141458173,4437086614293820240499064182014,4437086614293820249297305212159,4437086614293820249295157204224,3169281252668908119269104424193,3644650234838908665829293298946,3644650234838908665829292250371,3307908780684086572791647114500,3149471793893482829642153792773,3248480404358026903089244673286,3248461060364195340917863093511,3248480403177309174984658392328,3248480404357900795702069695753,4496476307207549781085215986954,4476666848432160529054062220555,36348613544294680262278551577203980,133601450509340172055972434709887325453,4437085405367964597072870511886,25962722379003041012127721604519183,25962722369331634563314672255538448,34401264525766285732600836907078929,26936277996459205673996728802874642,26936278003712760627722096963097875,38944762048520955777487549300512020,30506011840789484866328297576568085,36348613619248818930118715507741974,10036473344606856628360154220197074340332442903,38332820800088761514340425002215771545349450034042936508178436426961185766642657850595144167643001924020483495194,265862475865004575045682733644121642269,34888101768912445249870628528559390,26611551472501989533895802172478751,281815240302981611722361493741374805282,38944454997077481061004461380474147,4679299414072934599334912317676690309667146705225447898383111534340587943035970815166693518463070828901799205,2896563935180329289225474785376220488996134,203560219512467966110938515353862780384808323459126531338718146220631834236234,86968625658332802554623747839752975527575409923406,265862394982955378107340423002442962298,265862476172014914599450145013847561595,281815158995077412869040008558193939836,1225164082099866185401966224682849827296641,30506011845625926320801142173078917,69726994863764960002842949332002786308536187635011651886678235222757406368678818070071321223931991482,353584789282056866021444330250694628796,4679299415441101228796228375067892190888664176813458085824620723428480452672745519278300396336058572537435582,1047163324500701898363620822031141547134595932498090853043783651388106381037886671888199030239,133601612976599390349296421338044175847,36997412994933269703086823033673192,37484250253796350409202527268967914,10544766670267242479508822560052658957732427532658234889708,10073617124970151057543529794725264670094214742056064525609986928122409015254266197697346361234551800508552685,2308629782974481707271758689476028361086446,163707095676245912167820605346989001079831575926258,154206756479969838962872170363994510836,1211771632513035459082084626156959508614845042540011428956442552107930217279631296135140295047491302299126,5457542365090772835605530065087973182155212440289210340589501610818426174732180297479145806012563671181144223239486150138,157130338340923956260304210153492876997173915686396,37484418632984506334753980345161214,36997244631460116396829827500611071]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8343067361865298873641462364432743052775050262824585314503501341172982635938370861271454875628282756490920265738610029504178585069066791212421028324197988827800467627891868571963737866072181566094635177969271379415966336769808668085820707719735977460598896939833387395036564460444101846891682352811029371283819359416952476614018908466851838888156945422436508815043994057461524182486845721211831634441321359633371354186547178119525913785549311099385685142042134788096892448714454107623056401087821873884062067246363664530722608688722060828403787534625753345786224880239544754768816342690872649447551772384126574225434523247822770918989485539684518874301594132001377729338014757891780046862929684875353002437771943324208624208193274291353167353081956562209771077144748234336052779308202248524425877461821248837506156504047573228525141769514537602808216264271304398600127784883866137202516197483283401854665995200128971050150213447902692378378798854889758319873628914971969109657994190057636009431746390489740186317409260658300447151855465769640066836850766856723386608270231411102362642923535275172684064958501053734196193733201321346488971453131841644246004699538982922921078384305470573571378432568650165662092851338873198368122862933394166713438706137862884801073660441753881227155983313553707017079533040097558652747249462002697827010466172487518274777967670581962026653195345525339686704462159649959423657543219531328251933312285732297814077396126139160258060571165614713786992811713508323399762641761114303919715828707729137638895440994175321953493012244075605304426957479334251183486961465864791815788682146918106787367374831087679664559925350034791006318088975813244181651333195553702845554327714905406522689125880634118364184925624248850977564434210676600919092908397807123435893901860705204106990690234205934942930047507434548397604079094059302820902356709182642148494990475890728039196348821981024818584067565682743276000797062157015818927829956218323028939982456446467964604707006521503171261525030936677801329901091445006022200263118916010288204321686044808404377705127519011403778361661434425489554432429091281112798143089548041369904205706722925848896852873556810875991930737561864973527023024568232176011960891454730396750309417429132673448213139177536243026575765691993314371029898130638560577532741527659920996981102141555105493218186309923383910041391354564773803734696794327962066087118725348071360587630932460809458325613521625587781168767663225051717872398123042740402213831444943097739239125177825992340850344098532496592377435945748591827964860635180082050660221432148060916146540401526565670920041013665934512722503401416587138687143637134988021850061640442908305947145153871445555585233266500776050186366442271018138286598869345205441139660660995426955907074943473764885855724216187141065182275167498618905676675739924452592741321866112899724495405998043178449420388871067104280832731324953420187927267612918270272824393057289763233125596692895384182878627127557600763957518996413093606583870427272027451545800653075106437287682472092979947889170562808044809736768376471224425309376946053438051940151244641511743733010816234617263823209080733851112189644709144194229507942428476357541091127539881472216614887043157872072434185677354296544939773199001649300476695794861693614645425858150515096128411273303577517127213632160854820605894937655191512122084564377001385625598068643673704060010925544313985898746870347711723280092398948572493678776162323886065070070856404980174541577878700866229727239852937238620952370944487813604774001276508881297503340476090871778599904582782627481007348493249973648494243575371149876870630140770941928024140387763176118366198119903031929191976096377474801071597335345877068126651972364800522155600278854594609295553155151326796084540971659394097401024507428415613974914621909117086696671916355719037791985656760236884392572456308126362934542774986324182244485329923263553741820131489545572594205724630581512)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2232718262727357932142241177914365359424205138887375913654584018540882751683965390324993463809,127827554260339587202590432376848333390453605041270856084446048430884371442181714644932099,4516285767311230720409044391429,37484250257423127868046414793086470,265863855375867962913309200399693518343,244591987919657472651178308204752180745,38944762012251852933385782236812867,29856974733472188510733840984479336,1341079759840499971006083916684386130050996685400184436,36348613544294680244246560344675974,2874788520043643710325391624171279861749403,30506011845625926573037897893189278,2232718262727357950236411607768117297542755374569345719385684072793402831973883100134157424317,25962752094399687247816819930994366,2341268975356205881830385713793776831862463,297767842768886324380384625457659942592,25962752094407951443202838046873281,1229689590450457892766544164395173909923610198004890686166027662513256827974474886484115006384819488790210,38944762048520955687397962955101891,1256566527356591543293233471761995241261069943971706480584827531724822330428636817828685536304078774179525,1677031144686099795064038543006562897467080,3288235946907562943266064570057,2177945402286097666897901109471936172791498,25962752094399687139712835882325707,265862394982955378107502585576793052876,26773880095735248403402004212553421,30830530399283615249887734573471438,38332820804573445886122866173663260123764259993847393625745906220468465274130150974551832765447688285926824449751,38332820811292679945733398781935814962426719409364522782960216668324278809282074728156125125874166007266996754136,38332820806813191062213785236244966812463668729599423564078329049786356832787512663036255476378998793829276030682,26286993318060046824709804441835228,265862475865002155865607695309296113376,204715715923870747649659740058528388833,4516285765982921018718397142755,3288099320875715681430851163876,1238648569419169106126236372545643212492684117655558307095846073410433932411141796018489375307245182621414,25962752021863400093087530986477291,265862476172013705378482625205320029932,751327671079381300143742187551609514912241527158019822,36348613619248819002193903611188976,281815159173344405303593612030386640625,36997412994932236667391094057834227,36997412994933269703086823031707380,36348613619248819020188510105638645,5268825141150053860269454464758,10073617124970151057543529794777145858783790747794543642468271389402736484511770533275026713358207340714759927,29856826164950110498593756398720760,38944762048520955777469957113124601,45369565804848620531806130606870562325443541303218286167649862873730980114436859376108045360573957205173659581007950990382842,10073617124970151081987961510739097705315563011196326112089170236672932680936246760188916561936714440556779273,212690516020829156466243086382749718299,126832664776050021639738188721172354141178153799647454019295604326519911622426582535214998,37484250253796350409202527539337111,36997412993724048735567014504175513,45191318289781158529746954191280027,2572472060365256038787520949288158401320951700691645017346412606528649582807764931859554820772555994505481830531223099293,19179936804909312769443233098106911814829119391,36997412993724048717539406822774688,30506011840789484884347094132561825,3723878398533350242383841367971,30830530399284353209722672281720740,69726994851541251325083181312839819881633281173626223969640447346403765074253088069182578569825589166,1039013189845401795367236928756854756399266125090758350526647813199260670367942807943251072963,1341088528850454624851922871694451445262287181683365830,10544766676478624438165159962418319496776630366195948197860,25962752021863252519134941309999087,1039013189845401784511728562758461435439486280526266989282586750795457791668794307201395169276,697774284895650399708929261712116639095249980380894638403618347007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6815815096761000311445611931959449573449581697558947277256409338530725830635575420425593923719453150561295904184182579658510523281082108293795955529086214317286081780736012261338142834411744670282620573577186871443627359740035505126788197164328971867377641619593822245638267003006803639580609466416928634381601543822549488229183318403923813106294918878471552867605013133338892072809933355365102430554980886435734538209608766330449790103519414528517750627696320098540972322295688527581395353956345979814824905218732217063635265394128512133343223786660734790819786872093606869977980386905724680522935589268710224663198675956401200064698482470133499338967931336479648621030682972463324781933671408230364408500696859775644864118629431539286032334112045603035991148291730995081420137392582923616112454995619521484487638680890783356774030610024367262607723604892741570400862931950239150844566043476325789365273680226490388001003248591659109032530899841520455726891460032578065382162623246981519111341669342965652388465204778558846243850464725144210569342466356728764143343666623221971563056031142119865140865923067588083688005060636859912458929403506256910746595377791412070739820950866158043359696656045246195015807445509156233355775508362098365483311878109066154576885362437367552073633743366861862124597894509485301565619296204228348404070901327415502378722372538077861962447482204835181687726684691867990509087704194611375701426196698280394397662051216874672110942271203718112253295287093586006866216843002649039360317504957130490121706135896818611410613350072031451803000689451601904336220536779461176130107178774134203128171233756382730678486230721099905666453009595243042056407353409024462403643929881885857533737989878731127009663311254306629347899853098061895911991396780352391296898728313382432089229569207965193359375040518681797706625168814276921438055931160050452278643259660403360728564889327751505984551957580711236055941675723397236481546343753349644217590160753566458405837072132394708797273618036916497493855389669564206440143667227352634605252942488438606242254971897746673168120440702923406142543640024629783217713865203507655327633726459356613655649288940584845757920721000639045899159463163710061174368205345386902021834473311122581001854428227374646173520482981795302686413683890518222729114479895090843477186081467757158616045961580383179257858182804066396894420865964868464969019883833751937235495313912507527909308294771637589551305931050255760987951783884519289648943949683415568657344048975054471769061444026236331048706055952258177800366782953241971989102849859528429336633306248710416424521087932395016321229080991523860866762638333351560791941922607277087108192637803825260636805512948419373351100337049031141101743015084751877845521663149840338699077125169218405569403166121178938743896229905394805785596469572036737980240774756039748624283061620480543681754668471003431878835055911202974289056671709706651798945465481340776006242351978404167577800797226716088839437025059662864431313487190643862030775354222178394507965087628143909758849023889806)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1677031148742631301095789977472634523883548,19983776343620637429534239497645663155725277216,29856974723799896564157659196332066,15482503024420168657194603115377484636374286352492702246806369342380709960637132937251,3248480404358008888690196355112,147926214596236313061525074901469581384643847758754976118630950521200074699983118689575566220927801390,138253991962742876746046859520825104432,4575734691981878789866722367538,2572472057809748060264721620922598721345908879491312171370285624624368238723766696974682625827769071929294494506340685875,377178135908714151525500190122170624356100795231705141,2814898825899734948486219871193763530479670,26449272401930184010181749831211063,29856826164950110480566163481204803,121319087369427989526499044688662689905019254315077,265862394982954168886535065768265521225,30506011845625926573000522282571853,30506011845625926572996116450416722,30506011845625926320801133582129237,34400957516636542958292661924272214,76562286963456630884396996196219243276795550242785545071640230862564713765838651096174176119642232920,627198254804636720204980192839428040923509147588899185227972897470461865970608039651228376050325197527129,627198254804636720204980192839428040923509147588899185227972897519462526807173654743458658331178628651100,30830530399283615249872344632399967,3723869935610413561348873787489,212690515951494842859704873955001112680,3763488853013491957046961412206,353584464743682867896637870471059150959,30506011845625926320798934558873712,3644650234838872628229469378674,252563705030939839788697532302248220789,25962682755250377395114879172909174,269408099157033899893044085076450046244453651451058296,350936555684355638941192705867319154813,354245183993957794326849152608494524543,249905248999747460172139049569671026816,25962752079892577412450068075026562,4679299415441101228796228375067892190888664176813458085824620723428480452672745519278300396336058572537436292,214361797395640647943737005498958981342110796210112916567739777446510203535331193520232587,1756051844265088187955093549065573529621382570885871887257362825890649353293637360238049990800,25962752021862366931282220647487636,627198254804636720204980192839428040923509147588899185227973254396725235063724193890820934464051590830230,163706025371166080703984609698564168187927975172249,3723874771756449886640411515035,2308629782568754283408842757536114598484125,204715715834672573900997489475398572190,29857420400348812579478538015905952,41378651200962255605637966210767009,30506011845625926320768148233296034,36997412994932974555168432090945699,3723874771756359746468746926244,38944762012252443247195142530570406,281815159173355286373839906644562286759,36348613544294975410161736666749097,4679299414073335145793508911403292424969415287358756897971000540400535371904621319652727559526733633302927530,154929522061197964722051639129158319831460158380214,227315350190566762419493051415436925116,1287211729547928504647561370817046115738516938911127742,34888270128757788061640817137621184,2896650335486922270927977336381814061734081,3644646608061341673967591004354,38944752108732128964166139625085124,265862394982954168886372903193915431109,2572472060365256038787794422427236531052124192129328560227137024494542452585279500517707889434631554314053075704788129990,281815158995077412426246040418568640711,265862475835275876673440246468148992201,30505982130226771129770626296584395,3723874771756197643273661880526,4753998060147964961446329063632,2308629781919687460694900454526919250286806,5620277838513471104152997434859958932336875735,37484418605178179447921781963790552,4753999269073820598275452967130,351586728002387962581041538487933835484,10397647096151864562432333131081485564243029811281944647901,10397647096151864660438307345725550454873405282600262047966,37484418617267437644061476641085665,30505982130228837633523022038735074,30505942510100884917547477791119587,54455112777958980425957,27422946905149826026989546490665191,32291636405231357677767748917237993,36835133924361464179372770690439402,3169277632975053047279622985964,3644646608061449760358647896303,4437010451524300507314308258032,3169277634155644652601455581425,3644646608061449813135206029555,627198254804636720204980192839428040923509147588899185227972897470461865970608039651228412083522410486004,627198254804636720204980192839428040923509147588899185227972897470461865970558516004732714861004006201589,3723874771756197649870732564727,36348613619248818930112118437976312,32453915507237153225034192329906425,5397655544949697129464526444794,5556111869978225804651614345467,5278689975690066856800156063996,5159874335076400882013458012413,5476883707463961467058070395135,36348613619248818894087720539560194,34400957528725801118401359754041604,29856905399157844589160423312759045,3723869935315211555790528485638,4575714142308980675212971579655,265862475855098636879760462186579237128,265863855375866753692341680591165987081,19983776327666737325172204517606521071232882954,38332820811293227793082207901186401064003167328880416556014618936925321813741812641807219763630946157012470307083,30505982130228099313362727255841037,265862476172011286936547585587996530958,204715715923878000761675388690687990031,163707095806940261822744487546271175602610239707408,314022468306305668797304803379902148598729988546393354430432662560597807337471411913433936467640666618842208654170385,666203901988619730908878181773434165614078317337702935682279200914628630238864974048709088183287126661186296284813586,676029001627708556155326043201182621144627874633347351399856502931419420870776924170518682312401716563522074534058259,84326752191325781616039300225887436409761797518808784489102943363489996387768012452078165223071664553109345114388,1287202963437332084736957993318950218541094544068843797,593311275287,211377857977181928090804712010078056301508059305328830263096993585151246553255993267034392,27422946905149825990960749471701273,26773830569670458164952863059581211,8762981469831269181649889574099228,43567665721489318332967196431587613,571203541823825923890977700525292579852040797721981548668926774240563180959219000508289770703444466833695,3169281252668782003083959245088,56520980519657577136773790349229915623795964298248279220350496592491136052072065715102303886077094916811927951649,8141592122286250270573137435448665654352448260348659734821,26773880087272767395863820668868902,36348613582981044467807019990554919,30506011840789337598651277476895020,13045727517036719166927110706241671148081301497456006076718,37159692092101738279995128829876528,4714380351523042100796253968689,4679299414894255164648430204468666286304059839543032915164758801424790835248886023590628297830765088477387058,153389468671458929960425020849052722664424858370197257115011160196166294120064751206846457109849151795,265862475835275876673331959958191184180,319035490701483668695998192959147776310,36997413005813306931700094663301431,36348613582981044305644446177335608,24989711416489013764852949767592250,281815159004974887521045105129060309308,4516285767311230720409042426173,4516285765540217175348414257471,1595471651057511637145781069908116348316134054427728192,364890367446768142612498218911770253635,37484250257423127850018807111457093,343615416905822228274264701989685369158,30830530399284353119635293014464839,81320617685375275251243282684201780665048678779551605808854365652686035956865222671461655750778784074856891783497,25800473008111698387069222691641674,4516285765835365080527230212428,30505942508893287263437985714706766,30343732754501496582094242084231503,30343732759337937730315707165120848,29856974723799896546138862640339281,4437085405367838472092169279827,29856974723800044570458016686971220,343620203673312794786832142917413149013,29856905399157844156814854521854294,29856905399157844156814854253353303,175397146434560846171046504265105433202310553966937,38944762048520955777467745472911706,29856905399157844138796057965861211,25962752021863252519119547878775133,89399794014,2069001871613459173593639282693170227157343,32454083870705731396463146419362145,25962722369331634455210688206870883,102284826981,265863855375867962913309200400767261030,138253991913213185178547718289151760744,2204199759058675126934482938276634065169484581376052806145678052249921413487278676438425901418,666178500078605457683858820407838559696773754071403514150298525510927920622343757623383471240671929839889421057497452,120541452653,25151990495518135063633940775213424,2357312293725581489278889859444,38944762012252443229196140943808886,1829385139413129687061088931609308483536014396941520536028628209568715254330824722500680784247,5538029581334188492028532508353936376741273227038735595109810994250972988929074444672344999492082579288979989916251429243,2297891170954439507351533885822,198774839040538521262847820946224116212067358316929,281815158995071367797147947480680503682,3763604910482614933174003079555,76562286963456630884396996196219243276795550242785545071729433844688064254189709842168576625946499460,3733735970368301969457898133894,38944762012251705233330202360158599,281812644075325389539402783025867790729,38944454997077333360948881503820171,18824324433768419273541641257097616,30505982130228099295277959464393105,281815159173334733749390673818695244179,16714488301824730090027308998465941,30505982130228099601588705628559766,3723878398533656491556548155799,36348603679460730148707435671460248,4753999269073784573876480514457,30506011845625926482924128467392922,163707095507465858256234090525961858784857899145630,36347989616469513300632329734068640,303082888374225821848446678623273130401,140913745711578420824692271570599319971,719027789233926692837835326342734256326496612975519816158507432126909969894553548817067124581869688035755,225985960004859883121437423467369732525,38944752108731538506212989186513326,3179183572912907672899575454131,5620457525548188950950143414262557164762896820,149835186243691508937100596598725726412517962414454216780665556422362161456932294504610009738878491061,314022468049418144225321995791969372795414422937907950668849471139609455156148646626499499909082098403310683220449720,47371563053654512605625,3773350051625434138254670109115,3179279078495198955583523264958,29856945022911246148011396324301247,30505942510100884899528680966625729,348932491296809660466281005539713423811,7798466497908233839396319416509827531331967962020347205042789598903800768173916533026069001411089908342299078,140912934415194274757947432848311654857,16714607144068501486533702535616971,30505982130228099601593103407552973,281815158995067740428888890052562917838,124955209249279773182705305386948714858718566449146319602949071087724986898712689929881392170148141519,3773490297352181487535102892497,1132574708316795968929658889488231364565459,25962722379003040868005932969007572,26044733439196364627935388213483991,13045727517036719139707844584805412741384391044381335656923,2351396536291992978618762897279895073634456661715475892657646720594022067504187149333510597410144203093607205755049424302993672608221,30505942512520360320617392126040542,3153236703537568345028925923,25962682755250377268992095346792933,38944762048520955777487551446161894,38944762048520955777485350545693159,249904843351555391124128105038241077736,719027789233926692837835326342734256326496612975519816157776324430986462882663364386312244167827989305839,2308629781919687463113195265973909365987824,38944762048520955687397962952907249,4679299414072934599334912317676690309667146713453774154011271240253204836868893921381633948127861542062496242,2308629783217791385889254972650641752857075,16054316580032813593240088590770291288841992237631653572523064516709025337550816065777253623110133,223313615651016807502533885965601756463919006924465175481668129030587074481556794279827961,36348613619248819002176310619412987,36997412994933269685059221793053180,38944752108731390950274806880147965,353584464723875827563219733036420635135]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 199348991673900425801507393186283175843038673836587612700286275929476262202285740090520229983562928933207353788244585001338499042463321453000661883557765530108361852182546974243973612497801090359577281625795558872190750750391680757662933631298039667736276310329349137903720974159783336303247347575476823412738567066771103173717469337466355249257832722905171060549728134031860572599974422311378662370508259865872113160777458709542590403116876195879033313717555770708354129620939462514883528790783648582763994994640041368788729760109058864621462885848540335567917003536102418030618793038328256657170589401400685067268703071286083750634976120268731410269309300353408670679715254123893058943209811818306317420087921323242021879423018050838807432628457251154479755597824582154779707898724391045179375221770981918939533402072900482638002447657113213899720390837260225804794222963482601508560028286887878076578806345139573426327163440102627458457851501627467289227056103260535638330537650794794334435409044966975498606470472185802598312540766338396014870524112512102688240073852176631274045843452924608769434982768341366051927410588421579705164553540380320806003319703481233583722077771514221936078076723361669645729073394989940953802641817166111770547879570155354554001887299930900747133222721223349700324275733341969455037932492340642798125343759406074815441033542055253299383006757107246946590290589207012611890351401820219555846247453146635612512795508674389798153582964263232470025639842635240447976578869689569069163340234915261968023866216164340925676990526454347975453581303814345461535240760718116887550041102840717267623379224003459779773523981197934314790151685064497502468591173781690688859264932377176051427383892714468198479001693326922252048991305788347609646686924739966900335351592296330840948196132310704460831928153869119381918002752551529289980036698268016985916109724635805025956093240873109120167265958231733447397926980387958441209044527732859446415591256646530123544416252931519056528693197287934250387538544149198191137467364233370879104243208909726133739937631321022541929493888125145070608157191924668460081621953504824669258251824688866103937850189272112801090853908923000974726198989736054242557327382393524852931923958410601239331912069621145197183145614936905220913316939564548702670588909436925874224565156272145611374573307781225758794490307928643124032434462080640289511160705061090484752482256530820865440381987201522644782426660855864186495572424797903796613277908495801734628097397278724175888374027184319495223626349135462178831942318715816918890964696995211076227341211174361251553973092347698587438613799312326473450652299123749290969654311551164025949336171655126527003281724691631842001890700706929853903973773376171880113555301596751648255219886703901387230384126918040428773444649264397713852095730204193971020573942901542303765943670998498746281392809073161402396389634946481472340967675293714636688861414123104627341832328332891875484676035455510809760118488664801429957928296025562710544194228406776058750721959276789274564503278323932517091027393264494877801934280106256821963527115411800323680587210627141904517312462712498083552412634508050896423155003900394998113956067628246537964393385737026000581526613089803545475752280458962873969387992114747729856036794107009279812250619212385754261981688657566103516720313087097435384482929603811881170827343891417779232983053819517698055404367078485353469137699538739201476801468415983405184602886817422599442406323011882082648032688650750852152247387748828485074812720875633087747204968247586555611653384506999875691437332662200860330186356746257606327832848194073407190299257664755181140779371424551643502419940196643654732608720025678370908332834115781972258902338728740940249420802003844438623662137136123398019280505940752088201143124040339570557918203726382070987462938038193778670175330302194800515719345096015160343581225117540418754304858719203913628603438592680958406248948949626669139447083749236364)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [249904843351555391124128105038241077760,287035709996581174147798205234362191605768635463314928302935390697512459412123238719224374408886260817970065476677819157780208129,223313615651016807502574332471839414473188102624704760320524844608723888729796833035000327,138253748573827632040485981406441773576,3169277632975053034082530236937,3169281252668854067275066939915,36348613582981044467807019185248781,30830530399284352705286530546440718,2069001871613459173593639282677774916885007,3723869935167637605399876246032,4753999269073694484289868012049,4753961791635416667837070055954,4753999269073784573876213422611,3723874771756359772862395685396,281815159173333524528423154010167712277,3179288749901899978995749657110,38944752108731095784355229017348631,676029001627708556702939748058883330255013395353147508201708913201419744000937773060777652674041218123072110887803417,10293792992105197951176672390855399952363500673682712901275123864234643164826912571914340250065965172490607130,5538029581334188496510482916777382232701883403625612804517078559032880517653891034542573360710373576731324242655136815643,38332820806813738308755126438174428345792555743610975499490883829027784239985235891676742243025591723637180832284,1592405421380752873125748561815830251067470930804251165,126832664776050021639738188721172354141178153799620216807460538802683278541611307444050462,239227959216129980051506117906300023347133603749980302439762976291168178385957862296885791,2060145019191591904061881326112,2060145019929749903983484869153,41378651200960041708103350944766502,160784092488722312939297649208754659926335821191720,285804709508811731431063030512051755563,10544497286284289839942591974602358557500810173340527139372,38944762048520955651366955906538030,980554908393378670689491458611,36429743257668148554839500790962740,42269690552945876025454252550167093,169495393450287224308704798802158295608,696981374021346674534600306441713573304890,4575734694490635975088954448443,341258444614200913996833975057638725687079334980983356,324351753498972884535102170589570439741,2874788522477691342063081152862347763980862,26936109643867417779956117622102592,680645160573946205408298928809460843682369,8762912169371864912962428359252547,36429743257668148644911480451045958,4516285765835365080511121889872,3763488853012987520906568309330,1039013189845401794463605325708717744936518906300643752029307930576309807182306472233437076054,307070978188046889818221470898534521431,44217762628805878349397486129551960,36997403091412955420031421109246554,25152079700950456572254124904323675,13045727514478734424337981042334009654762817746528887708256,303747420925522479700060763953562917475,18824324424095979590810715439766116,1023633074170099912856261739786761302773327877464929769198362907138142376134542280301336426498935887075951,36348603679460730058631044003797616,30830500683886525986080696978283121,43243335325048703648575686997056121,1077386947982395736888914571106330421388131313772177905558690873463044068688665298518294714638604322314876,37159741609703309695206124794845821,30505942510100884899464909291297406,227315350190570389196951915093632981632,1069699889406013868998261840515,154206026144849753721635833526206339718,1583419743359142987388688670030970116413065863226301065,951961242420438701098122851174663433675656667831888945477232328954622999464484867304651383443431998200458,26286993318060046824709805784013451,103855923787075543592555339935182779823590622102609124077410958,170161873499202367508652376406684801679,14604573000963122890918333606107798,289791501119667565757524818067067640472,137394892148245466316869732586806952464659808131738,25111423254985698341095803805211146194404319159180538088331932,1287202963437326636231403270948787185835954454936427165,285804709201811064316636008327815830174,3831672420585703273945420019742591548696688969573855614466540440085778290398534307,30506011840787714267134203002624676,3288099321908715335158465960614,25962722369331634527283676212894381,1039013189845401778179348763477509919407619766607648296380279335346807694769091966819641694894,676050796176311208189664801540762172612360778157236170574307508637241076137591665178997087516727220406375886929107635,27748455833808976500777612638624437,30830500683885788242436133570353847,3307908780684068553995091122872,3211666673355196745085684786210872366706301626,2177945404801116462586411520497713007827644,30830530399282434243902862874024638,4437049137593412180396773513924,4575714142751846661379248822981,1382948127951373643553947296583581988535430464559848135,20988882395506568587435417288877007137295254008981451894995126916367308284797109231239632956163663858010779157019404491875473874231597773,19983776323015088476077190660504084262220470995,36997343669081848736244026163108567,314022467994354011262783400991528164226795517516029317794224270369301670612717773730917013257995479144240226838354648,3248480404210452950499029424858,137395427066677095457646972267588914289944867281629,314022468306305668797304803370451307064156683913656082725221417697514054499036992765114532276851657993173697076239070,26936753373896624423361110571653856,26936753373896624423361113792879330,1287211732447025380456542379216689491182803934688582372,37484250257424161011815332364720869,4536115777825301100790985169640,34400779244806634040559831465859817,265863855068857623359001335084450585323,281811183622982011441178835392545430252,10544838512208173093143353877486380855474323731895815510766,29856826164950110480574959842728687,212690516020817067208064954489512499954,18290428008263123649507702857924307727502010397483892673333408633170493803529249919459378285615859,26611719851690145459447255248673524,2528961796748179733109210577251700479303112348070367134283348067094971507353136574435452774941067196118955956542982931101645195549431,13045727517036719101590237639160722680409099958580824578808,2528847396715725125937542398786663179133551003622489021586947885103482487485530466510568851243835015617625989986656125340979627662077,20717255137115009339248675149035307242115665516052137737968730411702544449262971539821400045804887037466819580781861367516589688715582214,265862394982954168886102676221156924167,121319354978374359577964099074269142554329829448457,227315350220309965244987583531793980170,285804709508816567281951479211538979595,38944752108732128910125143119895310,137752105174493358258927505133664580885236662475547,188998312146058968138545730008404739886275250491799331189451997892262737327155117908138788,33207904660844987030389,2003732131537373706293480676285270674905978,571203541823825920409593621424043346217511475857633547183549082619473565765791749159295782438320119847876,75535259635016297304190230833849068099305893843303129915628490,2572472057808922313403622965981139833040268257692357750917375283802863219243324648825689457838152792693397376038605003754,3238213283663035533848179403488369528414124083400026680854011570082788581413011148034118962336821458266219783915233713151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24952140495236862223994589836745255399111757019853572426078377082436364437282923273826206896836086096071815716662951234185972813503388958894068914452018830996178834604008534505788768173714979390260594902609193569171152569307586524744641086846838312576480158315576873717634968396420746341110651688430757826799696273040092174417695809136858296071825510247751031283940662659594473662395714984620948209715033936892459255447542768676737770882150974416206484060267800792231596030775297405112256954479490968363966006002728565905064277130028089127777694837190693640572919147863605089351847578512238389526775439667372587473320753838345100668118959883809134478427965246379225623842865989807157322713277884473123143625328978421363793627340745014436069711615269910112973030046469973174266932877650506597499050030979001615700962563928154477513900463702332297986774749564406013512339218277124392677870330715234095640597547468374445517562481480002239407914351895405436037126348064875205380990389571367428545244949932792235201519204538631396328589730562171604606035078295502715028525908866222122562173024094910342122322720919715434991708152870160481169234124732844206160809479198708190222223297552183776136230833577074016811581940076247154593903690522501948859921032926671565982239369160366803647163089031357266634914422964275191357715200930574340872275214434226086270875945842493274988451625275771058684762969374770255806090651573573444774733917798901088411103301124494510965728942949478216766333878466768145673559306692626168460041379114497898577410207569623888172645857693381459194576455998211638690487350149867251113794390508209310094796641044911631571664875051203615390011120217704189336676412875831028233701439479220225177131635732974751429837358134701955672416613779091310777862070580313061049547356648735745776504816002220650584614564312791157253064397427442260816342932732004590193089980986470389864993504041062028359638341844478342417618709575818700346920980377401271304727619746285549098045690997878017412618413608150446250719737870804833146569144958063304356346331734836794531211720458254098768756386652438479702795592969322187239549105263950794290587402499595127291672130043785598536340684010780885882062752104827305494120152117149085680585224243870401772669034820641785318332280447676004052449056837170383445099842485007115211544791230931206326033263889291705666682387533607459730750371106049814444219612138052487490055340150171360592903147607732382013272803831087735376800422792549651556063796842703452434406202645941779338288970939536331672983178910510386000871314540649662789923189634150175108978255875180151204555268953942643934522892188471412411810398137689494708127966743685829436500050330315570511544001894193615047847471652853766602466433072552678191486149377752986391332350192472086027005931265736353108285238218276288683378522974889763495019724531922773878707092756399306048057255737060197172629888237305953773129785693764622978042638260642079522643766537165814638838169977972674746296742684777919798737172947047670189407477170226605796914006029748997455852580879755426318188867241044186649750068654396151966099074998225025774285092188490917259904252071423430947606052534502707220990280763463961574467927132300826280642105672974438974978981212872399511706374903503694284348054382123345863703398242046417414393939273965658211377542)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [126832664776050023738206112039260308458901488539190782130716491085248054747732321077665238,343615579333458902830439810956124036567,1633829685685019022778986807749491705479817316166291408785995685118749759617845810646680182233,1225158100005779633317918252070759031119328,7358114763638340357954643268597617716008297501025866539234495562676852643718444558159167748973471465941868003,965399710873476999402817854225408987673297672921481562476243288226768135403626372510121693206481855421926,13384332785131675834618125020316729884537714009942827451837916044675819548814639853193272039153128,252563705030939839641123597313348869610,690848944202028469167963970462723214418793275052572535831681262413733743071483314210156490260035179093865681077247467,1005754760285669291354363052848931905068113102033293803185886206415857406638832204816418573534875705515500,29856826164950110480574959574228461,60127369418426118447678886630844478936372799499734945691671619099559256139582190584124701191361329976808078155249,84326752191325781616067828178819109326120491422735523873446870017070001454128698084715099914761268338412648242674,3268310416200443119517873315316,1236408824676991315346138517551242834714110938388332267926003305142422689797699518317964193583064487665141,5516518345920857878089835912697,204715715834672573900997509266607873530,10348721929557946407712505632402277769360350719]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 415891672628841340786288086335263337207376507539236707627825224398283054528156704409456852659633040807380057682022927181146338738355454909676605171240879643499611356775398479291708237680510263691616456259192578225954323140580169030688879938861421301346699859738969005115081218621759775673299427202408916808237154119079481592776515642220090110472942109561180052456399744390565630069386719131090939633088932302812546195998868245822018541981913270009582766047046028453956835436109318490305375142346220831523705658098302924565234355722265722904168128186545831856976146710289455495798376845511608489318318324099155152216665280364015491955999354028516027189125405039723956879976116838778603753336632926383562298079930813180924834885289128193983654112387277282905411848906970195667418965202585224873537144168879294210893630537548233235031217699484890055134389263930922124880180748902311320817950912594468927469568272342157081972524478162404741852520177540796509974047863385491748799904599566502664740486061890480610948793967140237400084964897742248918490555340538799532732267202595518706202020065336819300817598314295353148999902894128076344890999302698754196381429164321771033988972287043189673069311651249548026891978509651837419016115608504893753298869035934279523158693744990319295049164650147368275642146542381655364770640114580921892842397334539463665463606682424123055823509174927750404130603206596961136093171479888321139900364080213472029033838620254065759149965847700871456133851480169209022720524578320229561583032520582747625435609810529415677418873817535059765182631274798623662389592986382324481400121349901171556548263824844589091486375748548362830072155247219651623266673586094624018739974338491492828096383695620562382087652493087597807552056083900631158001333683049534261333443672627564892212268163268921533617775807837558333516137036782098337476475236223649928611945695726874550274455717167821216546687252602038718282684149558982346108639869647966721447777793520421351099258884960708625848874369567563257075433519022318860585769492917907390438438633436554529590155546566691768718206304277248998146926406133993989975259349963010891278307332740570205860871271627216612144513455387538266026616442928891175817487415166531457521553971943724060602446347996436922245869970979987579591566935425648555559859700957796000419196895417740740209038931765455530165686322932439222324857565642136398944489262022891559365092890901535908519453520273782760293506163271220955779043211801373186452458725363350945107044020081064227117137116435840562714941528677802863745842839239383353831750393005924124760901281267427593990305905231619631496830234988282376680048004036624230376656733406650463860716608708241574826281398860445438728054350532422825264336119020686843728633113568891646)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30506011840787566422932642013617665,289791501119667565757524826864502840834,2308629783947948232936842063320129469685251,353595011656118440685056017081438379524,5659251085311665257630128871998947393725531241014623217574844158399149978424171452020982321995274328323573145077377244680,287035709996581174147798205232447746434484451412677962052574008464680051897812751396369549217748254200704359573470130988422110730,354246563187936337726579473214343552526,10036473381160545531380287884733867377050525201,29856945022911245697644836249050648,3644641772357612848886253526554,993848156205877428237341806108847068824440280237317665,3644632099622890358545768160802,993845963730354090202053799078769309551248141340220964,30505962323187766345569868097265499,348932166708926524136348511668171513693,4683543096328022428997257015643566264308309855,29856974723795764439373782738968417,8141586158628819130934744450660123121291832237798641999714,126832664776050021639819073501906156292951258787100966408823309768669495814040745656033236,3169277632975053031883506982870,126832664776050023848539664154889472110841136806271228977220003729728436900935118933303259,3049099504547007381474554782094345973374940,126832664776050021639738188723783775588657977936920512462575156501358408616385796280262651,30506011840789042432707510090342396,2786647912360114951704711504004884942270287515761610119572477546704101184979148799]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5508770276595063684570082076854754429323388467498866383504355720316035860031262211121047475798520418364730708009608472158230058672799133928012682732018304169872065524903715931028354006590520223917953824462862782046297575105977054845264251917490095665874089207810303598908973340636764325063409167980921401856334995778163613561822965451662578410691578215262605898437348082589641592420300952513123816295648798524392013823849990314817430975878625805359660248532014534998079275861222463130400419272311776966899021912592371947457271725505128784449516247539695020052497624116885561634479806069131708625004661694590079389722346179634320050102074203473069151057380805769663354099346866674537379461783076399579749347663332101038458953986208347046782117268699031812249153631935124672320365865694853727279377021032594539455334441903555780433593165453177419219292295200838601718763803236798125578505260106600680222381788976021574192945972705559111764901266520492313903322688670240487550639727038482912449431948620851311618683046106624065541931771848379225197130762144070580024662179879232676132868833914737667809538769773131238438384867464486961333995518676228639702603945503850567898569154530711439449770142037758734586157528195915790974043635431156091247043160291648444059411413090704550494752949355422116419684386340268832556781285520326163779344101784691727762237263159891970059655756086316461572503038476714330017829316166535457831372773158827345749708896819805169251581327787105210764985318189454805545545864745592934983004318033213530322338649717882473073222407453353491191514359754639230561237663724182538410266289552912828166301176933219451830766467622367180781286097127674274174516068420562526490932880713079745798346672329076092031514155826784922842255069666405433508174532986395333580577974359761757855076132064849761330871380205783944685227010726841269762803958383383083088085431441190275400022451582718112426663496669843137091315744139637501741064302986776816182232667984124751893772411204601996110135748001724405877453652779111217430951781005534561023172107035052942312759100357610493622062607119686527850530737633197902280364780421353343494214732649764927441623076311545646422785213504138555749095186003942095582263296555161546999348720443126080224304325815918093080242591828456160276126679213620646568441806465617078429396289210633290747136331368381344469778410375934675037493626777691178835828632288269778697641904422076228853342391624058757498776387874720353801723701971429063275015780670058341687375755271038374094373567129811376518831729364777419278022896559714023696628069685471260907714919684299793897431166216794004087170379824508997652357183617099694270967562673024669735620094443125518199341558419411728403683731301462667251974011452687513734996622362922480212289094325139113398524221034484059874966652025833457793319147096305637732057895770)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15482503024420168657194603115696261668537350822377992243946848181864329891852178268231,303082807254490927408365871686605709385,169494825542826785575759956382569668683,223313615651018622496423824021037934689741185994361617833015409298986342407269707346452893,1383005125801671045934714585829428514612259402977550750,223313615651018622496693453107394589572455130186249091115105144822202794939044100984381873,1121653767938955209359599529885855183708595,223320475730208780685247322516301603280134304412816226748532038704846244172726909702087152,281811183622982011441178769421579330033,1368971379469637267547282463476102183724618797894340798119535842202228882102990835211681530257034767441777127381630898724089367108320780273951231]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 403511694510283502829326604329477927754104760225986619280891079908496885651291659502453615780596954117140922727437205206945420493975411020931850364941550473969699394274581910314954874865509195358938192257484567279198732679349134474959340875883751575376431354775514206435215593097436316531619138826843752518175799724746826791479324618127953406411712905220629527667321747735960176572569991247946010599300821496079704300151874514104533897067574135855356173279770346123867094834326890064849703342996033452966537245449714289628548275634973606851645571588164021531744893769610469997800692113424769772114021818775135330813089813696458420992893927410730164400325455129578966936105833225605064867329558130514581608735823230033960589722048968436592690978056304801637441869590060893356808208240878972734629909880260290017989689905067847878470923523348445099771990755579102715052728288780568003983822388922770070699752761452060739136637238207494721081525463763249282046328287858424029986189388161101066984585174047382029289477253487852270374860879853328572774252199421922760797585576389875502369726481516361665135213555698671665338224964871533337837502422496191137887189279850627809273375817856477700068432887509013503136918656337951978367658922943783598001067784399592720747213589138185215494529939624812021088063297859057542568598489206576278627723828413111683322042315760166089010742164336892227451375738345716993635662012366560924050707046765258060789309206239676443431630553179036132320642638525351086438434083846009716785606607640731416260440762565013717206701416192522887870389868019952505460788003349640191385337661584605931212854491085947127109673373167495988474372650591791082804688360417381630075488358087609694516047917930246273802632526641253794695691816376794724645145738597626132065494607341494656035064933638419974049901865895596056027875100940517434832977829206374908162246698578351292374515101280127217255495916372440141665753920562235125461575469702403482646963118088060434859262004523561875150944986919533598805509030730495271689150745460486478072353586300874457897310088391418339652332864194831769601704226222498501746664591398260248793032619001776249984530756875594861573205898206682945472865386808267943959457411908266764993440545114135180372120653798852528629404148232220155586739531308430969960808983681149672470073707563319975439787459863369829908177564109422438242748867525181207093890050119751219955316088725393114058701314307197167344988684258248475848194237082548828353514439984124539629380452186156029603463658631158214393826794432451502816091924518291613439521035848948729307867843090423255165376239358417191436684537186669816159015781990343587671917009177986478900492267815104885007937272246619920442976623577750345381291683008249769440749099498512727004746255600946259773294304036108)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [27259962848024734191457986330693107261931297118452345926881729979781615571349771756095,26611551472500956390102677898502721,199442100303347048679075538054554356139097111686192485044525858139715418624955192254243394,1633829685685019022780532839394132065959069777451033640439138382324594064854546636929943839299,1069691426925276478632840241732,109371047835201809750243920167021448128613510018122638478623871468761013130469428668270191526369403461,109371047835201809750243920168015367007356541351071885893076150482077477580309540220588287989899174470,3763492480380742175149576856135,895967623865973225473998216252081522877640440586790010515228351492662691537867833160056583207134009860680,895967623865973225473998216252081522877640440988622601294591337265088148832896103578358930956651969225290,895967623865973225473998208841388805608282676911363470128671978491354979591481035270750072894765326770763,109371047835201809750236511283997284870109582457283580964470496240559915262278573604966411088380928588,895967623865973225473937693118352935575064888698494502013307859630459117791149735455159476280929288299085,895967623865973225473937693118352935696392876826453072575103223243935764041928254132752740229038592860751,3723869935315049426203943150161,895967623865973225473998445983587563631850904384740767921507261988283574823356188079882121100854829359698,30830500683885788242436133569864275,895967623865973225473937693118352935507660083106538872520028443692419230543798022407906653664390963896916,4575714142751846661379519193685,898207368608195844476885164623732631348669128543049476460377563861863658650124604319799788549563454956118,10293792992105264770037731793452224840461751680786361339529509933724648913242418341148803559825037836733751896,285804709201811064169026026941120455257,571203541823825930854656521794635114640055143072308139074167426156540793468508615592626318288196699529819,8220795007605822208405000177161930292279107697658246119262585125068545172476430804173163825476219238766191196,38332820800092042390476489378848652859716249696780922582155644811794325084503445028600245811355907955174875963997,60127369418426118514497741225287902735474559674191431252596911497257965184327936450786264059769721057432079278686,4683695546151472998891178289727213347167904352,64639231644710600484181589018912178529922335814825632782082081860375728492603695419470769521626720430943505588833,41657524977319447509379147341180510025884494832226,676050796176311208737078253538281981108355385717696856575475646538101757747743436221014484827226440872084843920466532,1287211732447286754534100805216910468709013154256134757,308697191981900039787297656101887595109076050246885860560226621542502736844626040174818866255482637361911279714641580574732558955,126832664776050025615764197806298740358999086736955411319491321532029873762990497858691693,154207973622649109478481197839203607151,194385115160649109284937266895939258811567102304880,3065359284055871379528296362861556567109854061060004356721,37684467386427219705420890111501522053824427715374464132864193417450684536494627885572346990064979154067072660258891069760114,194385427414638031679541371719454257294722452234867,308711158292219181943665074542690921457345269859591804822892142203123156574158210146685171144222551360323845873090638684270731892,36997412994932236667391085199467125,139213606577682076026877718164925830325994923631223,25962752094399687247799226938991226,117290546968631103260647884819991598511076786938495,30830530399283614961624373072929423,7358114763637906436688663035118868996384244775324925774538928560588171141047471701403091749738183573853282961,26527443219767587056568153943546133657878566637934696294523514145904230943024588047127268867138949544990465161861685259117206,8385749967848935373142001153730248536017834436503746962650009963942998937908595926849494556447657504773612189,690804753951340802999027897226001052156213385662158189330167706186511776490898192999737560817173385306267968549790378,2493758680758331580812123675971976536957615,48253138119921617714288523845079874685378261955946675163451753475662446535733396324016622093340738398027987919772,7780443273062188560980733917126729569059014868694908060003331834088546878039176677095992381063218825904890781,87771946927969566997013585818256619490201804565917267675323753997695570581235683450683383198538376189,169708076022949644137925411492023798132417847639639987385615225841062036057396533798548584816668592112024998836807412126064829090935353746431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2947595485204860130913794942992739861528931431883570554685658646517705856819579735686391207987622321939149659122138284850337454458763831430631948225252998563850899237275875079650691748020289517492604282829421395997115510799008599804363411404218094715399138368168741026537087285500245952059472722913229155889330836959667016998659654768339526169031390570767882881882042011451947505533782234893453205524410996933479770245006013141043278703175765300281565193445572959096539061751184414706583276674363725583244715873710586446470187431778280364342640205291129873636202996329327284209356074379066565427356527272533396396544073484265454017753813551330669444503833412422775859555581416493759057623026433336008267961494251879771725441639067499320274610549848846560616929226920361182809216894573057490608602156825234061349198499046652447109286518155430595345536068846953595062176478643485114229339743146031521523619564974819797246037955571433474011371816901919712206212933672160394643612482891576979945956863533835794659974062516734710669718015756204641575457446322255078643345273231548980496761724070482514094530798078469701572901573904835382569875343133625610714330860252316211258301008021660593846708471505258658088472489972415379651892764780712182679238718779268539843918999169307070190598639893277421202315801585927098300765697382521541547297905585310696400408747755665114612337384467031271432396865855450887018784099209445457276256330093421674696245419777591424223296590630025648814308884944611801979055401857484787049751651638520259863058733179846421967665058659448803947326982399129387031816069901762868110826551951945231188056555624947451903012900179363240015278303733836653300774915746009817495270557524419854476065386525567644274162723051769458330245478216604767125114358360560658050388153068255963737633768165444117633543340599529977064671228275395442655435205175684297873406567904288768506770018705849796698769358455244034788710565348144960337521287861820968385982870920620281108836217702404929818806260058184022515346416660553589299474825941743977798315857924216139160437639307028203368572717474057466331465135690508671955263707835508330800279102178002740554279268476902557763485111598688101901664414940143759619292264577845324037119978439730297662316312903711970893776659956902543552969157795727088552399496370537631156445521161355842285837829809896244116684602745751311247083440805245658633017871117838260236702945877349748980595545665959651687766319166072445458645008756241106072390417209447749895021137332094528038168662684191694707409066123138098087028193152362541067479703936121533602575814393148804137564566696707058954896672561914444070124873985155679584170479124224887122802610105353745739230311230459954330356612072947801769069133701114851581149942091531958748422872470941105867821558618166587877493048618794200421251769079778894226550279745633211548934419354629898720848006594177421884514562634471158984967597612536198473828122536133591409506501550650903678491951435896452994279991703546306640900838637701860)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5659439476153791768733862581159426205379088655183792022639523783321601059913647367747533319923585503538767041463542981696,42269740080219444293412437196153996,666200294627212588934008497583835614189298658278894961907277357229973502847151261867694036307195323356029956892238990,898207368608171400042801293321462294627464287288596629206291941290340000496805440854013221954832815989905,1193853674575621185476013089823244443288285458389265517553650832160124816816513454451052593778227639592082,1595471651815824086181754016966977393485680878293197993,7358114763637906436688662549422003165107224091203492109890947584801178349151434879142208845338187194620290274,19489287279121817907780138703399031635361669762243787841874480340825998430528937764329,72302214167524302869350887606862688106024397107577908697484417907516577080610799109395207464733550452650012681708,30830500677841897014108343892354541,36997412994932236667391087615387118,8825953877871785876597967177605162480808640352603147351246321986887526314743992234805065004676758956870313457,126832664776050023848539674028519613964103741923188429974370444841664960023690485839275506,571203541823825920907524053049292992585746759678811548130015988166932966018021741101797194595250743649779,70000534789107595111427735054523805085561265784801446610138840969535668567973562073725224245042193908,573444380992369419152816005570277845508656547825524308534121896123603930758589399099399672641480263050741,69726994851541250110766919750185144376155209381353206150983937900487513674732405091231850820962199030,70000534789107595111427728720929163642903355030395097581727949724940639712364383051035032341683742199,63734749182519828129172796582945172688068909467048162955745718162139190301994411870170886911755214882394937075192,70000534789107595111427726911898679127637974895466812721997151014353066617973490176122663970560648697,895967897405910791818088399250696464218776479126571787066724705813584575301252050217331129528778154419706,70000534789107595111427735054965516843527736307185143076216844313786292040468213093666276246745622011,70000534789107595111427726911677769301609675977086328911871663232890881810006316214920932669421364732,8511596051213531507655643913885618536379748515658855354730112478633337350540391357860553303369213,571203541823825920907402599181918365965388423494836964077181536700903089495655205017101476406297578546686,8511596051213531507661976514675587256449317531403039597729691920702500967183750104648968434722303]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 940025271788256345721515228677766248099135380484898602090510863786181979750494541717171922110302661688905024999726261540369817923970775114137821284486983715014880048321525713228516118054193824646131444220001312608234366025781314839398421128810635409657087704449024306958106932620556490651275844232503496684199163058436819445601038041045092274971851325582076037337304732209140776901276691761428947121730172714857764038680981910302612373565121382546446451693362281307063523450851365321970675814319708071038160214029305266586178461641371647384385181074493731253035080866970465042330479108288068698454149517946323985748631406954135963670458891592379913346231485810126423191349901934298999898708756496653322217435728789313151823462976052722749158620129359577556490656867555800219890370538789236019653061099209864317345674269704834982416325841462784407934576909703281818366816403968158654795767678095502575511771608216415454293378831204929248291325108706813080006743970211639350432679794623235787934936472987745782366775920504395560015155549985112707544934792166439115005528530581333803498938349402860776121547075728835266730249812245929760136520852688895577671440224359102081208873673935626117607746058173109443398663085708486252543261839989695511286392886680305655966884983783775431306564049818187142611480779756198579496496661628715682323064553637653333273689495895125240004276083267077731082680308162782972877918908738759169975181383202551699411981639962118869111088079157725643759932529043835370950612171204643715561875555735342297310031234876002742093879126329564234596661325651591813657188916573327788765902002164001033941478516832060452579671973373682422931180532682057899016428197931890692001742322734133792898447725373497730671160458679575843515258227398534833338919481344876551746375681342929952957257620454160145863023009747539192743638569757899783754610801187289351143311098628445896581580098560140439775637511734353896749736898908419763305488921110122905259808825383225077470728197726767729900742625308900528870801844036821469750768315123528494533475264729413447342713652645766914035945803738917963239876969722605913432465614059323761056545076543030799196712468858880817338996933159280488640698809107429547579990688342125649916954204555276160652695838926643439931243039207563339720921898615031572545017358376899584307437926533411077944251582142321234140407350243740308433301455888220388273082396119474526519717246779039832455314140083753418361133159208084574409304365665021079410160108580788479307530105641725961988865638626198696070619031757386186146848773596121273056758608034251694635106590185756320864075417405430159434146626531146581928790846078515582100815309374799779531514586436538162154327632823577185054445672169372641824002718414358007979146787532308359815367667777562245193649797269891884008654364866188315605464882026197480879819505523948039022886731120876)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [70000534789107595111427732339763290053573743380064836718644541400606661018585032919877295958931908096,8511596051213531507657453165279951601933241812299616103290319822143737984353507882610676946019841,37159860451947081091712515110774274,571203541990699903114580605460125414761175676858985786301025762750219761923693660224126808817177158854293,166631436995644224129559528472750663546732093220504,63885037550862884580599066202769018143225510796905046277203096669577422763373522992729166876390219134622232585884,571203541823825910958934263919764192392149196543016650614862087570872018989863675461293618482994342897311,29856905399157844589162622336018081,1039013189845401795367236928756851944110563112892836607485731967500021921062566407880768071416,281811183622982011441178789212788631289,38944762048520955777485351886038929,1069676919372557115727129192341,1077386947982367209930689975664526458866654380102971599750973937982404354872690075994550681296950396037031,187009019393104197619080919906320013362407886986155234459861538985785699125354770932541374,126832664776050021639738188721172354141178153799620216808109645234642331976473013836163038,15482503024420168657194603115377484636374286352492702247083673957728248642221732112369,314022468031065674988098576462324759519418854212799604153606787885644096901273181541480212956759918109115672839694325,1503459383199626781687752656234842255210124852679260573186279112043487792184892108471789529087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 36612061011623361385292095361679727204015669293681053115765400539110832293925509636537294697835307192346080688022932274871580823159748197668749471580993808810475046066015152285203808509416970024384561253184762634338061011651434453579011743667426490222435201630624998401624590478641743258455243693315847630237965833081327240438567469753808155605479196837402973355542974905782208328323871019276600665993695521927974875989687181900282743446068402525376677272935774226495089786652960178486454569712468547121763824703097454505683672330419503439958104744677991521357144096777854867239388134705217529152233710994269907788008726193401329332010299514729619526066628063990492047348881588886119025478306060987351014215191543513811212344252737204698764483417775578159334391446572902330605198064540802934211779413882466290520645572129943561008360946579558990139084122052570022891114276217062758854511641992826166080284628971318881294809193997731620529116673869863212331923898284894874091950128693181333131123354873296672942012407209003757539235318520444180015082463071253740343380955714775752916058153115548594727477345364650228464394081380608033034042569574668958054008883379842952577321903591235132908275592206915463971167068298037108804081706308899442087669902653878924474458324062345973120768370485030938520442754572223730273671652108367721390089047788925916147850945975252632856460149541335284835683956014074620369514942442892523742081752798625348963115845378961351242322018637449208552833937576512777333260909498936494166136119888847522372912275350230823184448207734029008442529481397063330370446412428226412876286194989958533036185355410942149086998321735601017091060959370390019772766019847821686179336488746496069762725371790120199466600629135205521486243275347679064794234965819559735763943553200968865628331455449990540444479071205803100637743642748009961028767369725133589090872896479370602039861638954975456097749752889780401682215867722028376270745818710354574582949075424127922080178876995888256009279534897040215352573630098587775051586758928518754397788967400401286628724575913973773517471650857460215882501654148444039504617290560178268289767498633562554362652397458290538903890300167479027362119892831518090524475581896816437577113525586085131480761027826421520966341629124887668860087038080552202799260863788328253177276437589327370355484879872076582372412048267426647818899278525921949686777384601923371512225888326404048222573891619011041978010300159189506167523099288318368073442777879262749772123818627240382341324105963178762174264948649060632225194158101192176750378405024682194113687896656970814557684824453712792425787191447304590965600204806824657779188090111205861648138335575726639964419852564755981903071873419279409523277461870244574488668716186014429113351725359731899085113537571661980500633377102999425879968222644352498464583551523531022913540757002174194223314528238)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [183527756738235691123993244169292267481704693930573800437778013842918235125599851214121057,22403290617460411514159331563634309995325280020821997123752198955434354858336750512226,22403290617460411514159331563634309995325280020821997123752198955434354858336750512227,63887698018222973851256955227150270281480054128840053434565993894302065611124803529374363657724566385380816955493,8511596051213531359418247102495489434620161523109796381382385477961427100660414276651282763720832,895967623865973225473998401519425296502431861733605124228619917441278130979551621662859361191987735799946,895967623865973225473998216252081522877640439783198370782800983025666223789621292634974556901372139251928,1039013189845401777272735242003843925124531435926711943328066029032567528117263033694930708698,895967623865973225473937507851010155869152210985016567827270711285418586975984892110776662923741614942427,30505982130226771129706851936807133,571203541823825910958934263919763861081361311312408182425882728304410728518589488839632318207276265613534,69726994851541248896354280263643089891619774968629962233259532175508590288490826365037909410125555935,4714342874379803979978128140512,1039013189845401777272735242003843925124531435926488816086717139628718260851123364517543782626,1158017758700776318107094013334149334838339130433535686838676986817106411862018024656961620633693146163428,145734091134719382992677379128814018956089533494783388373248240133890249347373845409971232858920036581,145460684794121506502130816350424316285420387315933714556657517821204266188005010994250393060049529062,571203541823825910958934263919763861081361311312481811066840848662453215944733615422629167789482887456999,571203541823825910958934263919764192392149196543016650614862087565432818842487431362683932534340375914728,1039013189845401777272735242003843925124531435926488816086716571632117675775804114201770830057,69726994851541248896354280263643089891619774968629962233259532175508914915989254058567850620553898218,8511596051213531359418247102495489434620161523109796381382385478529354382649099304300067470551275,69726994851541248896354280263643089891619774968629962233259532170856048934141463428085275593799739630,571203541823825910958934263919764192392149196543016650614862087532760393894718571180173121294523827333359,1039013189845401777272735242003843925124531435926488816086716652741943003944230031729105152240,69726994851541248896354280263643089891619774968629962233259532173514748314626538993937977081375860977,8511596051213531359418247102495489434620161523109796381382377502350013948647640930801779302574322,143546840409936371068304876901696397590736364063902153674784968540595557313705557061429819030154356979,79967857157698094525043610948973377813637217937092747612356167546959227684933424614414413541757237531938484496629,42724575324255068993270958875890695225961767511187903881953686107234534433185008294960377029599482519969058165959293239666934,571203541823825910958934263919764192392149196543016686540765120865574773976664815832069544158604103362807,655096685835862790349157260893989911071549979946586565430602910033516325827544430668909870521743313926205204231989496,141359589685153359143932374674578776225383194632996964597549055226937706698353066994465641471802452217,1039013189845401777272735242003843925124531435926488816086716571612304589337548335940100008186,69726994851541248896354280263643089891619774968629962233259532175507941251383508773678551352683374843,69726994851541250110766918845559447209622432634704885770609657796815758474415498532969475759140874493,8825953877871552183749229433976585765971848122533810487522235944951722362220767004241265817653117734027897089,199442100303348863673235105196347189247633234947976400677962873931331139082442498958797127,13384336861194500267932498961716662389860522416200821247657685639156077290021090890867295087864212,2223938345857160278957845603630546125587264123620738074623170430089482759895985862687724518247735629373227522973665785365104439699868,4045167602479463618422861993238067766070311370237194102103911819656447033591865438372705912669233426619270041803732134399]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 58742596467152436178029130921536661951245647728896971001400464679562913186816073822440830753099434669597718733739743918261683896170257463759202348283302501413944011840684256687258357484269374552895863225404086230575498844240703844505648278371137633941785780131895206980445391084809550701009305415468228872525385487013193530221695946116722957806350787829560646517808752915533687963975620876557085608046598248891480199777576629024198388638893609759239123263932231626490188508813104274801053045085919179035671018162295679743720209211225965099536591487311524057962757425049991153186370739993022656814833943842857343526111964534553169755197598268267500998912262648855611751569894126006191318299608417588130599315603523003582578136782166771275969684532685866850379885652160747298385896395940403269933709040851366045941876152487460704650323216457242135661572554833192036558782050659947743062862100624693603273524389629236396094612321610787385784200013311288375399382704342135470057430279761730000263008958209228436845873903125973340577484617837848925355987606571532205848880140609897227887510578010003728833319310294662936234889329660625249488225473893605334756493486685331621896982045701357322019026047632273057711793340162106797437132458064812912117938948006157515597267743920920680437837046731128722202524557540532739977020243493462142396196348486568662520915200906155271783307915655025304296181857549959089685143103583772523474049365407527365192529569730658673043581891231968392985587388224969260914917486233701610993080543934675989672137655775937385217185853796403577618513998924228274278273628867513455284362538950064537430788282163954452433245138707593085754701781614725219284679620462648514488654609078981753683350597028871900173772080639232525662192659135107878970760655595283887921021083919599482489813756189714187324381848492708021608569857507371747320186603005381518706774104363728560066229780295955338859375009397906852170282019154908708074027905726538677286514859826528148960142736940008164410304952090170850840979719837714665485152282042451372796525690182812058106248110807559294881715588492891886149311360655178984070716967409237423961539263551888656620200412574961532516739233770064668075220109202333684091088916198767226925789768443527417063380531752098830002646071745821281113303202799195280418062222555636484307827551245354417810435889023821988209579217651009154293338782434602761879775841650889815241920966279219997702061467793179103148036803722330486861803315506689840968106209822665258246146907925702020968212778672914708483522894564107482605956658345519584579685886585528956333722987997666417773963999094723319999700649691420939979393934015330837879697630163922435105793274060764895927386301555582694523990388937694213479801258671377868572615469323734088852511244537918714637386784774884256921104467902749548151370670410983491497875658978431209968362249868812426892986883543287761308225309826538492488649295080231684441265050685020052066561446890)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69726994851541250110737269738003355025337152036957042862067283886081578976356084944069242860624522045,8511596051213531359418247102495489434620161523109796381382382155297105643530203681390838759402307,25312290480581037828008196557739621921562612951298845356403526,69726994851541251021304024703811628982241692930196555232711107145943065803455007705585898491163552668,8511596051213531618808811140379860955038473462016657335341148263363170500632507094532675216714653,69726994851541251021304024703811628982242094762787334595696879571400360831725426007933648009122917278,69726994851541251021296614011094359624478017503656168676338105838231119416657118399075586122480462751,8511596051213531618808812134298739698069806411264071787620161579827620340744059412629138746485664,8511596051213531611399928116216602451110912622959143181965920062265302309777443790752237228239777,69726994851541250960780890975224326406689804634688053312219244942369319085357302808478972286441991074,7890206442547669825869592284496037409343244466070327687131345130788982939932291703709890530632153669428161443,69726994851541250960780890975224447734677932593258615107582858419015569863875980401742920395746552740,70000534789107595111487023318752970118280232711973106729065428067826829187672064980132220135308110757,69726994851541251021533756209852383192705490880953961511621602766826351291809927531123792211983051686,82523071487756025077125907164089882849163367560426916774802548215624750757909575055349225505704063848244993698727,69726994851541250960780890975224259001884212679058560032803306902482071733644255555656355748117588904,571203541823825928366522570373624864622532176007005844313550832616292602734790361226654678275431799565226,949721497678260897882818876784308539741344928032119874268090626527613351944531985178589973511015682386859,69726994851541251021489292047585253773662839745310268624277055761382507487243510508363883344889490348,69726994851541250960595623632444620494012091156753867275070899901838503920513958425665615098768632749,69726994851541251021304024703811628982240889338556822805342640149475317556914482623559592729292942254,126832664776050025284102904287326421120238193095422637797134976019440568107355112814521292,3349169333111990642881180185469334278024710026879349840052411261474487713572038550467399966947702310366723440077493611471,4600154710257228967946885999906554584027150227081343732658455269339690754851571561461376831982244716643140333777608354768,126832664776050021639738188721172354141178153799620218137661991213371288795345843856190418,7798466497908066965405158659348729242949923833425947281611016770538641835912346421174249451713926592727198675,30506011845625926032568558944955350,7798466497908066965405159448580202410061707860950323031870175667315086922284924489143545851124229702179466199,69726994851541251021430009212214483742593305669617398036931926494384379004292097635247438200226032601,4679299415987880527037947481000825496875426918573899229401668451450643279597188805151278886460969577433115610,1039013189845401777272735242003843925124531435926488816086717139519773490846414414717734988764,94231964637,69726994851541250535614553282099500449083673024186779294097089362226419404219043514959696960008858604,571203541823825927870656461626561295713684252006438502887425156735020799559069012900216767555612377721842,69726994851541250535614553282099500449083673024186780391160068441458688494273952089772726633902484476,29856945022911246129964012197555198,30506011845625926320829730280713215]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1878148623774871104049202453923814453880916402257051391853431645090926617117273750186462682592279316278132210369570401902994630926387332695865080479472059090603594397605982637983057668821257838765140136539026046361363421349181143899607875191159164703378587362095523909670901664743173698395716688431768110228523664107144656752927398173122317049974752125163099962745298315483478638625612760427294039887600121600303897215296435099762966537845890437525545501974724099287321939746019553430416094405675794014039197930174310631681929268638906696605895789376303561031369707395500449948235230260707528898681123570709686639491517916466807988291490033024762917355918353208221209499761810365943613833651011943120792862664823214887735549615481798614607003922395032144602024158909011286588636225538751377516591903731591919208667854624374668612727360296279185159157289931728234923052877759671190851440845457806474654381306701589753893947789478495832357943369580972661939510802008412639386571459218024857195626346783447102850512104437064172302790753468074544210875819393902087794608361861812058811344804572469373761718701476323380334875610153279782162851173573783691265174055006961415851017396925496681587030650671600644089215174901346382109081453778777742907960443401012529108747272571141222296449715910619921326447701512305559525672471837226654365838432299837433699099851600096905147995772157661619189826130695768981232091692312717615292784454575159655760611359221348645364657011496789785120534588247534490390935406022414710760716933774665343081556266363719412047819881283845886755939645486514938347827147044338802692445893074408468346114975269145905461716463047281477584279368396911101870630740631606933414227475830268051141486339050956054697401702876123910688575649384174857042506852513042518899974553673073536668424929495556652490773997295433243469403634689069992222054746220993582489674667702851339447017532962510941510769043104160805674276995525633788188449743861989529080324036140928201622313545439078430408928964953916669182066181001371481986166714053344594993328554174169751024321794021541290324506143419018313764534290342117571263409956324142322785802788342480347640816607027557140734972803487721891344729803477096229311549561503841330846873620682289408465336380124450840615701897416031003708481196419365817996582663211597404951059384582588526886534226252176211869560464223660219940191692831349161643562999261579139976137716963905687507801440917096914286572476759973974318064827767951494407386696887125424248819070767460676590832064317049477002447735748254462581556128593277199463592233571826949440344819970796584513800084010249409339368522753229206060629956025687741466144226539375390156115917461281432054559162857387049412889823415402386413179605065344130872959178922810908879729596597116525307554172201548992080814937781416289477644850463475165439530725828482898246789623191048225827882711077587005596079050089681148680)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30830530399284352993549892046990381,3723874771756197647669024042034,126832664776050024621535254995432297526501630316828194361747335535067280714846002359675988,8511596051213531566952050326518800724583596378912373852618750597400708177077279074198058281577561,8511596051213531359430912193822757892350291351094656504409382652464172950460167123725945118239898,126832664776050022412976424022451885547379754388180049577392266370137297401994266884025527,8511596051213531626219504299387938278159476745639910049262763850554744244197186928732058060696761,37684467386427219705420890111201120354913057659310151422045882208823260255307690462586987523051662541502651591019032941276349,69726994851541251021304024705026403744082424259534137467013132067863022940699724619516075022502440126,69726994851541248896354280263643089891619774968629962233259532166203101842442954087875842646818794689,1436883387809873280631166011534083413401316458238454987,126832664776050027161377910614359771302491787634773560863836616449785711111561701687930064,1414231470423881287824745576535907881821491576981351944599081409411196288949649566046423301270786569910368873741878619876250854993138,2662071609910668235890493966417263983042256809184071126722046760113740318958038712000746397264792467672172854313508909334919823600963,314022468031065661589685809405632269636908491745090666700535858379351610629789950469205915292451940391932168457268618,126832664776050025284102904287326421120238193095422637797053598793018104349604343984532942,4575734693014896455789260090831,43812490794690387782687168869608912,31403507686869920440858848740984740604173718355556588802906322757679447818157560640044928455688541427003696075123979383320025,951961242420418330737934502997798670584892041815852205580545531729715707127204261183783056692194383605210,8511596051213531359430008120305750540145924246935833073505043700026710219915807794614763956317677,2297891169773721772634578988528,3644650234838350151290476473841,8511596051213531611399928116216602451111010702673758598852854996475039929565195390056056978779634,116206206350148722013907989627757933774085195773555357786238652812887660350692733675836463163753213427,1077386947982375366529151270712345869084297970715052811524371905571501068328737317904678679356655035067892,571203541823825928368040428672217186727648919877491134371391918475329715680056157048459946637195965738486,84326752191326328996149105318316181117080281581658814072703851363978015502317704158743106564144275308876264484343,218340383286918941080980063484133548062914445416491698307263489261655479511431460524502522,227292201542295100639776943950776323184722656130843957221191840845732350457657061284097531,131516961423628809805947961792406167106804761542106896337758938184010628962340552608083677957788380668,2572472058862060338685853006952411777239439116765910252296388436158332306929309565230164685492554955817067357322505989629,368198669670530788854199629676627421584549960996957694,5122600516654298231723281012128748739667109593247167499352627443215871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2079604172373328234177933102194546258110372771238565292133304549257789033218328685318911607474988131432583623316894033127261202452360408368877714731083105315914064644937129240254527172783107731102416002202306616458440048366692180293605218621925257124211369833069853912487657212035922207358670226710249345939301535413608550444776093154115572968364067719068892298325384959309569682396740636567418139140657587497873091603237044961168161175055936260541100154096524248808589682193814812687170207663460860140530489415211577763847372537338823138945426935627588436837658686775105477390128911945274680082893928578347172519844218025742108036628818741394960660628365341034828228396765602355984235205571583957394590568326223534123578955928366736871451969375853752835490753921089730253390727257038457390956956777714098492727590654060371028115145521661669894037601817157652772367438471233079894473831193594862248713273292347074820034916081270642730294541284837456574071438652825020870069660374618667668978976226055795025658123542098032604102489371059590350242368847556722502181239323074435963748260325173476488652667484204324440201664055737462225743074022868892790558592626835952463339406786665508242566069760489706191076551572956905955502076830277307085295738160134631586617275729734751688456651610705832759468400985495830691433145621063361771678030985523631818613951260189002290591497559124525161923870942906857826314090141495508634262006254238958815735298010403609664272505152598565768657691269746033510448352144953911105315320770258141792238518810976944501294206799070731515534814076496484041496804137022758388905101981909027026179060239743063454046894044709647313402575716713233776805165697742900037689188078868892355400257480134459159904381970024403906440303858687601621083365467274072410787983511099700071632299766882788473090514954282549440861184699135926818227716137709797489791967179783319144922908328264662151024472641183390434048053987693160321680062816825919788796194927355243100302482707140809884134032447162524734262115363265657975233804380613601076910616640472332576635643280910718656607879517439041145234575587550092983869145253943950993898433360211125780009333041892765262540334367588118961433931709122197722973306888642436007124875641320455505420636015850198648042583059159658315094759817950953434150600526413560981329647244621053956821245865897644962988754952522538297163297488724049636001172882108661674992210786331261481789145608444241169219897472497962458740983074313127654421839530532679771300676322231266580252957404947674169397073660164974673909138394993797601651393239904204733715846631324041423628591286982651463389686645520345572294345663538656817211979484844323836940967063261566368784722172156646084399374507187844603893118277208633667341909812262702750830471398044685407931450497741715535769853972057400212271315166373722474091012796098848866288734216225767821182630505257061175866162221613904034061649665545988181863635197519803781813883975222656121402698614890261427411798235012303032827380720)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4679299414620781862575589490030705549978511862271247830432830579340464504177001127582575672336146213262962177,272033104737963665526107651,1039013189845401809841248083421379184345639251176746832185395896671732270333396448317798461352,8511596051213531359421865936851092565788028401085095468264817504249220889302414842219206501576617,1039013189845401817082671021060045283241294554717690159245517560782981787584472093781869572010,8511596054197835428535045802094069880109615561969485641418665519302228013529332876743586571464619,8511596054197714011729281694027137413740439092037820490991224760582149775253724195225761245933484,7780118508980146393304811636556136927692651603546483221345364601025352701566649697864191859460729396535603118,82523071487756025077072931794349295744258335583246541770679915721095662989545497034321372355166337487790038691762,126832664776050025615386728933273482917106474484719859514707027527602944658249490586775478,69726994851541251021281789004175275606589260191864002700675462878778664616053636669241194732849311671,8511596051213531507658357790977109906584085151531270451152519764102129094314958291518405570834362,64636571177350511213450350784067777819377465329369597343201749487651027844594815800125629408239602637190927069116,93180765891338513237587528176884120964216797802431,4679299414072934566742336999896572828695324780314486339515474405383946035153645338512590751812346576602509249,18418250380649432011517205115318212,126832664776050022633832307119750270042252758899736483079377259032687341092156810482266053,15482503024420168778543982802703848479649895261358015631814902850207631770545513672646,571203541823825920409775746645354599645163822395161530458319890363914025237419070248627206788645205946316,1039013189845401777274281273660001813095200880910165275784669545162549223543098643899828252635,21073691100041133900925622793343433341084706418751342814691894553740017734548159967683344614861605068319316666512720290492415]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 33221935506767352604102522743430544939913822450487041792174346196806839632925282753636405831703797098706077298460337444366415614378356509512800825317712409885815386650328840649966765354803284491194249811670368390290899120194546305287294523650224643542877063953863689775156232099828287440618257776690717434008063353895955529035378239194307681012066655224674006472447209586569689954728881698308776073729289748620235700389017885903120723018389267317787577260325529739955511145046113062945968403518508771379517642635541143232909729583239135642603394015863702950966419714750813851990966594359467722029234428144726559692304878351289517474448414726516224943375399085646579667706785721140494188345374505029517041348083915965759911461504885968879398916179807890572967242651005494554584841278657106291929829162734381716307784708977110524211781091102078392273873322503817041630735976968645749302230483200685553657028429634572330236904214142116017621112724225266002395612209321869987359953163084442836809013708548548035635263609178839721531670269300796075337734796448630019080565381510835764494450152624540780928512618383556965502553992501398988949687897738229834742717673703878043444208600389979763564266147649511510437394873017833551713948576645865475089262587812181168225701773382940134948031680526818030990760805340179173580619510627199670194922611758376130546134630334999072161633745036020020738550723161517329525071522400961198344010105907078269370833591102845130589207655750011698925389259808425063967614604380764663411906281453187870004154400309170393207724237521845533461649996888656836657866898251741510011986219905616192995130632388029249225976378685219623598283573148404448715723885471190616141358781433261398832335079643582878495222791299083106695128496336211583867321858005835166011783520688397021053749142078242830474757285499060265983864876447666121551483662356063412930939890203009390166896684669379193715951939579363467197481188989888202164808809517431530443510162515507370260777056360644565255694155831181001610212526175591677677425404631781193649942835794282466130801350684333571152142247361349266395460076024368226822181021377234137955294028961316885230888745043668056216376609148149226150491014495503086332739805720577271502084391288780991204236044708682637840517866857638969537438495481897273301767744189780937485444270854894983356024929459032862439869040863606457461206147703094713613733379089153278075132602300832900254164699157641817303270392444791218328950803021498549052007085627345414946824882416658949863209595593564553264728946480769132634476810451654940891161931041320650757233597278325905319722956625569012600069512337133108973762989062251185367512794184497745253950776628815005927132230120552354019604711418740335299276783312444348329152869048134110570708350339015183140876557783109505129946081031825524522666115392646137685525733311942655600215630752259656766934450442516338520581776250)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1889953982473165119286450575607603105026158002013269317237105632614819564190019716]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 133 s16 12288 (Replay.Compact.unpack 133 12288 4672772832780091201443410762990026595282587761188531458780976096108468403447083709239146486320531191440827959669121628121336102418949589448231019245335775537598537037528327691952499362550658889987445344035862311863862171328989486175774647428302033431470148043418787032219093966291564782018189776623119014821628132516490932851811549681334565609471758799201558576823535619473001562245327655443303418570818173124002427001024554952228446306267680046469740300292464411607088048954564585497284003004179671665412923103892998155543888824999131767433053537568979115255055130766889794285857232535031285847320064870728049298009538594107487818692346742793551779917603387834649164478421325503762648882961664374005315437357498444048512)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278495705208395851718203466715258473312301167388718858248 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12420
  rw [show get s17 12420 = 61514547676923695490278495705208395851718203466715258473312301167388718858248 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278495705208395851718203466715258473312301167388718858248)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278495705208395851718203466715258473312301167388718858248 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278495705208395851718203466715258473312301167388718858248 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b38 b49 b56 b60 b61 b62 b65 b76 b77 b86 b112 b113 b125 b127
