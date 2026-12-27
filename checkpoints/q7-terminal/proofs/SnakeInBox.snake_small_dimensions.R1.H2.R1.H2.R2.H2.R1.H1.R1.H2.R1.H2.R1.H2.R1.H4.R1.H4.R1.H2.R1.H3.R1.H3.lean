import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4374789) (.fork (leaf 39033669476355) (leaf 39034206347267)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 48933166587913))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 4276501) (.fork (leaf 30238247673863) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832446984199) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (leaf 48930482233365))) (.fork (.fork (leaf 84114854322197) (leaf 84118612484121)) (.fork (leaf 84118612680729) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 85218258296859)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870935) (leaf 34636696870927)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 4227361))))) (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 55528357404677)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 35737416605713) (leaf 98410250543155))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 762625470141591779518863147028)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 89] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 65425170161715) (leaf 35738356228151)))) (.fork (.fork (.fork (leaf 66528439902263) (leaf 35737953558581)) (.fork (leaf 66524279136309) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 70926620696633) (leaf 34638576115739))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 48933972287557) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 44535523123271))) (.fork (.fork (leaf 52232641437767) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4391243) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4211023)) (.fork (leaf 4292943) (leaf 44535523123217))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 4227413)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 4391255))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (leaf 66526426882073))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 119305132515401)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725718556701) (.fork (leaf 861672761804897222335639683100) (leaf 4391261))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 53332555800609)) (.fork (leaf 4366867) (leaf 124801751244899))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (leaf 65427989127267))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 68726792478765) (leaf 68726792429613))) (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4260207) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 66528440393785)) (.fork (leaf 66528305946681) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 68727732068443) (leaf 68727732068411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732019293) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4358525) (leaf 69827243729007))) (.fork (.fork (leaf 4235779) (leaf 70926889590849)) (.fork (leaf 70926620958785) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 101716168220809)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113810124972175) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 4571535) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 119307280507017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954912905) (leaf 119307280392217)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 4407719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 128104447402121)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 105015105872015)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 133602945163315))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 100617327796375) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 4555191) (.fork (leaf 106115288719541) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 101717107875993))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (.fork (leaf 140200551866551) (leaf 140200551866543)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4587975) (.fork (leaf 128106595131529) (leaf 120410416455883)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314800843)) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4538827))))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 131406606491851)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (.fork (leaf 4538831) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353681)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 4522453))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 4407767) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493337) (.fork (leaf 122610379350171) (leaf 121510733439131)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 123709890928845) (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 140202833862875) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612367) (leaf 140202699579551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 141304358772959)) (.fork (leaf 123710025179345) (leaf 123710025113761))) (.fork (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606032564323)) (.fork (leaf 125909316690019) (leaf 125909316427875))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (.fork (leaf 4588005) (leaf 131407277777123)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 132506789404841) (leaf 132506789388457))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 141304358904047))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572060909600884)) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))) (.fork (.fork (leaf 4473333) (leaf 140204310421687)) (.fork (leaf 135805995245751) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985967) (leaf 141304358953199))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (leaf 141304358904033))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141303956250817) (.fork (leaf 141303419248833) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 137998977949721) (leaf 138000722780211)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 138003138699351) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 16107044899) (leaf 16107462768)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 0 42 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (leaf 112163071557696)))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (leaf 131955757547606))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (leaf 3121163))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3793035)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 21543125008)) (.fork (leaf 25301221392) (.fork (leaf 27448705040) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 34293809168) (leaf 2482323)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3088419)))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350563) (leaf 3350691))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678371) (leaf 3776675)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 11 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 27448950830))))) (.fork (.fork (.fork (leaf 29462216750) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22482944052)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 26 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 18322210870))) (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 25301532726) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 18322292800) (leaf 20335558720))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 25301614656) (leaf 26912227392)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 20738310220) (leaf 21543616588)))) (.fork (.fork (.fork (leaf 22080487500) (leaf 22483140684)) (.fork (leaf 25301712972) (leaf 25570148428))) (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 31073075276) (leaf 31609946188))) (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 32281051214) (leaf 33354793038)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 38 1 (by decide)),(endpointC h 37 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 62 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 26 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 26912391252) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 22080569430))))) (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 19127992432) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 13 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (.fork (leaf 27852144752) (leaf 28523233392))))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33355071600)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 13 1 (by decide)),⟨(endpointC h 55 0 14 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4374789) (.fork (leaf 39033669476355) (leaf 39034206347267)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 48933166587913))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 4276501) (.fork (leaf 30238247673863) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832446984199) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (leaf 48930482233365))) (.fork (.fork (leaf 84114854322197) (leaf 84118612484121)) (.fork (leaf 84118612680729) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 85218258296859)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870935) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 4227361))))) (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 55528357404677)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 35737416605713) (leaf 98410250543155))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 762625470141591779518863147028))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 65425170161715) (leaf 35738356228151)))) (.fork (.fork (.fork (leaf 66528439902263) (leaf 35737953558581)) (.fork (leaf 66524279136309) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 70926620696633) (leaf 34638576115739))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 48933972287557) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 44535523123271))) (.fork (.fork (leaf 52232641437767) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4391243) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4211023)) (.fork (leaf 4292943) (leaf 44535523123217))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 4391253)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 4391255))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (leaf 66526426882073))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 119305132515401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725718556701) (.fork (leaf 861672761804897222335639683100) (leaf 4391261))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 53332555800609)) (.fork (leaf 4366867) (leaf 124801751244899))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (leaf 65427989127267))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 68726792478765) (leaf 68726792429613))) (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4260207) (leaf 4334095)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 66528440393785)) (.fork (leaf 66528305946681) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 68727732068443) (leaf 68727732068411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732019293) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4358525) (leaf 69827243729007))) (.fork (.fork (leaf 4235779) (leaf 70926889590849)) (.fork (leaf 70926620958785) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 101716168220809)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113810124972175) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 131405532487823) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 4571535) (leaf 990414902064898750246514917392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 119307280507017))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88520954912905) (leaf 119307280392217)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 128104447402121)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 133602945163315))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 100617327796375) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 4555191) (.fork (leaf 106115288719541) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 101717107875993))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (.fork (leaf 106115288604825) (leaf 136902151184553))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (.fork (leaf 140200551866551) (leaf 140200551866543)))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4587975) (.fork (leaf 128106595131529) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314800843)) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4538827))))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 131406606491851)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (.fork (leaf 4538831) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 4522453))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 4407767) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493337) (.fork (leaf 122610379350171) (leaf 121510733439131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 123709890928845) (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 140202833862875) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612367) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 141304358772959)) (.fork (leaf 123710025179345) (leaf 123710025113761))) (.fork (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 133606032564323)) (.fork (leaf 125909316690019) (leaf 125909316427875))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (.fork (leaf 4588005) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 132506789404841) (leaf 132506789388457))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 141304358904047))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572060909600884)) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))) (.fork (.fork (leaf 4473333) (leaf 140204310421687)) (.fork (leaf 135805995245751) (.fork (leaf 140204310323383) (leaf 140204310192311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985967) (leaf 141304358953199))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (leaf 141304358904033))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141303956250817) (.fork (leaf 141303419248833) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 137998977949721) (leaf 138000722780211)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 138003138699351) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672)))))) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (leaf 112163071557696)))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (leaf 131955757547606))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (leaf 3121163))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3793035)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 21543125008)) (.fork (leaf 25301221392) (.fork (leaf 27448705040) (leaf 28522446864)))))) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 34293809168) (leaf 2482323)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3088419)))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350563) (leaf 3350691))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678371) (leaf 3776675)))))) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 27448950830))))) (.fork (.fork (.fork (leaf 29462216750) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22482944052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 18322210870))) (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 25301532726) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 18322292800) (leaf 20335558720))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 25301614656) (leaf 26912227392)))))) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 18322391116) (leaf 20335657036)) (.fork (leaf 20738310220) (leaf 21543616588)))) (.fork (.fork (.fork (leaf 22080487500) (leaf 22483140684)) (.fork (leaf 25301712972) (leaf 25570148428))) (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812)))))) (.fork (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 31073075276) (leaf 31609946188))) (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 32281051214) (leaf 33354793038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 26912391252) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 22080569430))))) (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 19127992432) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448)))))) (.fork (.fork (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (.fork (leaf 27852144752) (leaf 28523233392))))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,62721974620447916003341,1862084285640941804983915515921,249914984625692740376979467474434691090,43974660955555465882030788471492691,204715715923834479875035254791665913942,2795589178279578608743152335584827031729545696354209435738,43567507215594198805125342282715228,252573765135816230549585931142220648541,42512821916204311943080085215842398,180786690887057399296261342489443831934,65041907921175605201674990179909239969990794612877,180786690887057399296261375476134842511,4536095224758256227553485590672,32886730854116157514563312765433374896712696565908,4496476306026850073976747790485,329669314529127012267222960764056244374,24502874215652748996693369538678948,145239412904,51226667722444632895062583425929471290008280138046962123837709,204715716399240931661029344854877540623,43567269502090665129625028923592978,252573765581478272060221599536183152916,4753999269073820604872522731800,3169205089899514502266808701209,271180037251692689122361962511932854554,140940972315,145237709084,110339658014,297766625527204496884829708158133866783,281815159004971260743622292214492959009,252573765135816230549585931148931764514,24989711405599679413259709092335908,129130860838,42269670743487100654289191162679592,149531234601,129667010858,139865002283,212692057483959033993285391561339703596,1110809266122141208188925383613398928855342,212692057414605377573633345066795798831,291121621541477460303176515835970392369,133428187443,129667797301,146311647542,281811264772426257750606996552715342136,159520016827088088620920342422063812921,25963385923326578785330459764068667,285803329829589708031888176537700602173,30506011840789780518678424959226176,3723878398533872701730916634947,26854801702185222375792807223038277,28337441763843861025095,350531041734651874949511390487171075796576758765029248638105948504,212692057929625910616795628322530791772,212692057483891333409445156183183167837,2206991148294064896001969964121238533673771585601999573342,28162468498567113545044618779306765689117291631316782585000026594098549187,122301957889589233436225337918140748237,169494825166450696358620714851479818705,28162468498567113545044618779306765689117291631316782585000026596783329752,49819567060796690287606275679172859276252320622930523040027104,1001911597385824040429772294869718268285410,9390997121324280357931705514478607894989183308731565033809184591491648147859790213139612414004927163667000668812478664753180698448801133710983631359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1076359579336651688145529498797214793216743419223083577928184358894323428795261408340651401262114283253122025360782128641034950099270320765577365443271521998420507576252761928146930905451843394838347227739033382897910288379434091183242460137340271023297234835089529675894000253648909402492371674383562267740337032596431356507144043359075835616645565172460297861518472632422422018713670522397418644023529618880962159168813042035895027556182331406316267348152732924255057105638246961601443789399292270443451492375550677819502326902719155356466102388318458637458710921425794098268685261768747406444562329548009669179729289385754491767170862678674114787920190970953160535381351859026528745382256201593170540387051031857331432843727034333315411718173371820265970444309759488636363520273720833929566190501823530468088200543783282464382596568430060587165989697088813505615840809944970190465284221284798730440936090584820165501219837209907301457980484946950107953141752996176300162482622029297800527071820015651679230236330832145064039754118638605467475624522837037650852261801955511057415517131373554550102451030084267747858179057261815937127474783708737494728885380810913259450895553440137962754768845863315746785552216614846041177596714061761331475019661882563963529479605591031869025348026004848363373150371709329223896022108925495813351506214386258135498353603972264727761203695257020036090285890438418725498791399585349101035337561676888872652319696338412943060889085805723758790260197925892786387336450727220183276964943248124856510766778469127893318881350534069333366334584160351853137086591873310568027319930874910316374203114411277860279783202559959680270938173187901499104790049242767482481082471718712197671060156887635208297413894447331994437573278614284471388455807875752514941330438831485598612855234272880021977389257081721976098331047042983687634183375741830081101822678129926462330539615995947504645651278065028275217504813129138460184881063584686581295817320013023526637925549116154243544654038219184374128810260902200103747941418360634472261274217516489002160850547924571384143361156887396134780149182316566470439091320716064791559451609963811336850572737097927550176811831552195406841704287946396553044371621190904036675660568117772423819776736794162091472824259179232118470477464424793482630465069821361029947563473388356360613608883323541734250502450138205875856046646523993169152298945101397379621626762563354269820337631469643759763425146823976620451475873402607169711448917044923988907974218595056554777514833474882636951061670692704425006028333843233684136991379540319097514528922717062487636942380599656222089095284594549522033967711822263555864266142871865174189439292118672018486610945745565406647536443894250607880452107429431676223221319757509051846536624046490564196109905776661028360229772405548293062065032884207853286550449680998858846770515231584618958463292852333404586898442027988317333724349743876046556565542314688696461610175516502612487426927988332492333670107889558417772197422600565409069507235622712474953241081970880305902233989187363503166063126)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [39674790119581311752153971198857757,3169281252668872079474821173864,25962752021863400093065534578922091,25962752094399687139706233443357292,3169205088866370713557492830835,2177964678688214697677821434983189379027572,43162096766047774152942870219264631,43242750948432238402841872903017081,271180037251692689122488069898568995451,30830530399284353119650688324735612,4199373111202938668743448072829,285803329829594543882776625237187826305,265862475835286759219624245176182510214,32454242362093741088905258800255627,38944454997077333360948870497735310,25962752089563983969351706162401937,271180767438245461506337321580575330963,289791500535351403257753963260164870805,38332820838172078710612571573663302228631439647297239991332793483722301315181713749936321816802348853922376520343,271179956122054270383555546618413191832,40242836246231324739646833957540505,25962682735907564155164629111149211,37321971159045143031472553543996061,36348465030176330186136438178845343,38332820804573446520244019451915648423752428663935962997534382135724225643308545938633779680625728165609717961377,34887794776707811614253449079100074,25962752089563983807211123655053996,41657524977320113908159717963498964063937754141362,42594189297145527381072347183256244,34401314102605517420796239815283383,329669314529129430118844100839923421883,152295843309068418765950526663242077951259839970287347926610467264677818082757509487902802059981296316,44542568424457712653901311507501758,23447356888771741744569669006987973,41945152189828673927506035142103750,2733473160643470340087429075655,30830976061325863755319076650914506,3268289863133308068728265839307,40242826342711010456606833787802317,4199313873395037688543783949008,150108592584285406841578024436124456585906670539394135490184696658267865083558133564679288882958242515,30830530399284353119650679734309591,38944762048520955687408959950426841,305741587804222453912633502745214980827,2911758290802529200292499755743,3941850149484205748954369037024,291121621541477460303176515840265360098,4476666848432088471460024292067,24502874109260193320881697697501928,24502874146735860711267074377716457,200734117808355358642840545602935657201,265862475865002157194043504385235358457,180786690877146625427060612515202601723,25962752089563983933327306921513725,1644360053834124834132871930343372253205250,30506011845625926320801136804270851,149014967221893900879569641732210032875271836363610019060342890944540948724213377787654478580519867141,42837340469862738669863241236419341,43486615319706200879726026239841039,149835186243687530351209330067379140887279274900194973724002554921944681098913143758863296021903512339,150928811606079036313395581180937951569955859615641579942215440225149657598512831720475052610415039252,44461359499843887198057040104985367,45110475893359959425771834543510296,45434994447018386152554990564086553,138791064346,138792375067,138791195420,138790015774,138790277919,138791981856,138792112929,138792244002,41944676733798531495709248820712227,41944914447302065171209562179834660,139867362085,42269195287456958222492404841288487,42269433000960491897992718200410920,145238496041,145237447466,145239020331,145240331052,145236661037,145237971758,145238627119,145238758192,147921341859502394917205522209006835220553501108500923053758926051857912084358757641455775705935188785,147921341859502394917383390618651222192595251648163412842130005641335972224613689826042721992008340274,146312172339,146312368948,146312434485,44218049870799285927118155486925622,140937696055,140937827128,140939399993,42593713841115384949275560861864762,142013141819,42918232394773811676058716882441020,143086883645,143085048638,143085572927,143087276864,43242988661935772078342186262139713,144158790466,147385979717,147384472390,147385389895,147384996680,147385914185,147387487050,147384341324,148457952078,148461097807,148458738512,148457886545,151202217946676912803764275549683267268583255254840741708397581961472841583157821526291045471469769554,149531956051,149531693908,149534315349,149533725527,152295843309068418766128395072886464923301590509949837714981546854155878223012441672489748346054447960,150607008601,150605697882,150605435739,150606222172,150605370205,153389468671459924728136777776800888633936424685733954144823352567882794582357197449514558648492823390,153389468671459924728314646186445275605978175225396443933194432157360854722612129634101504934565974879,42269848960903835281478738002482016,43567923175537542188611362084787041,41945350216704183943947613135672162,43567942984996317577863393238553443,43487744333112172858460556668048228,44542112777886345611356556604085093,45191149885203199064922868645237606,44461220852975272587126889360790375,159525209876696388606557190382930498408,159525372155780258743670604733745140585,43812342201985809133755960339600234,44542588233916488025066368329192300,34401264526974030852492955592594285,25963197756440607443559670334100334,110464673197593315712459820389240643889391703375034114850009052379519739519054244331644184453811082095,37159692081219635016118158491751280,30830976061325863755319075576124273,37159692081219339868212979138925426,37322020676646271670718814619046771,32291636424574613711617968346076020,3169281252668908119266956415861,3169281252668872081673844429686,2852329912262680086762054226807,4437086614293784211702045217656,4437010451524426632295009489785,4437086614293820249297304687482,3723878398533908730527935632251,3723878398533872701730916668284,3723878398533908756916214698877,4952064843050818288247934423934,3723869935610413541557664486271,3763492480381300689683561190272,3723878398533908756920510714753,2674044787859293618926168249219,4753961791930654664802058638212,4753999269073784576075503768453,3941811461496542637806823084934,3941850147122770305940413682567,3307908780684068547398021354376,3307908778618033211142551573385,3307908780684086572792720855946,3723878398533908756920509666187,3248480404358026903089242706828,3248480404358026903088705835917,2753243933792595895187973280654,3347527697054273456135469601679,3446541139975180761164048896912,5051104882929962842485103203217,4575714142308998702820923478930,4753999269073820613670764811155,4753999269073820613670763238292,4575714142308998702820921643925,4575714142308998702819847902102,4753999269073820613668615754647,4199315081582879438439014732696,4199373110022220940639400629145,4199373111202938668743985861530,4833217762395335503453115126683,4952064843050818288243638408093,4714380351523042100809141457822,4437086614293820240499064181663,4437086614293820249297305211808,4437086614293820249295157203873,3169281252668908119269104423842,3307908780684086572791647114147,3248480404358026903089244672932,3248461060364195340917863093157,3248480403177309174984658391974,3248480404357900795702069695399,4496476307207441694694159094696,3723878398533854687332139701161,34400789156790314666822143133881258,329669314667782337311174340452933964715,4437085405367964597072870511532,305740695368295163999969028906449015725,25962722379003041012127721604518830,4199373111055364716153771660207,34401264525766285732600836907078576,4753981135186526394226968138673,329669314667782341886975677055876207538,30506011840789484866328297576567731,4679299414894255164648430386771741533963472755665552067003055523664303403076145682649179831152504965104735156,36348613619248818930118715507741621,135596834243425440452749669618531963830,38332820804573446119746444248866171057246152879074697396216599653930593377259328753297418264657391414812206371767,168823957093254055133703095283208956804547094123448,26611551472501989533895802172478393,26611551472501989515868194491077562,35374939035030261663501614721930172,5620457541502900817219817707998975871757128638,2896563935180329289225474785376220488995775,2341300877963929563555027906908830953804736,30506011845625926320801142173078465,571203541923962552343289596565905581507602913858675057654561728440591668340505086686143141696596972475333,372202987712335879953086845153663128518,285803330275256584802972368094839116743,30830976061325863755319075576910793,252563705030931376126233574522846286795,30506011840787713996911619969029068,305740289611161948329642283204863235022,2232718262727372800571856401414904356682032306366721433537141716699235152557180417166648349648,30830530399283615249872336041448402,305740289611161949215212099532488086484,372203474579307724337596985681841820630,314022468306321348104325679562823343835204579111064955372588565213795851759800008683382221458671837238450593041290199,329669314667782341886561352488838501336,26611719851690145441419647567270873,30506011840787713996916018015605722,329669314529127012119036443856387707869,25962752094399687247816819930993630,25962752094399687247816819124769759,25962752094407951443202838046872544,2700651025758472939899007879572004011414497,36348613619248818930129712503493604,37240900967143111301280301044536293,25962752094399687139712835882324966,38332820811293227793082207901186401065813743993339776627607746195912411676704531165152594683508082889252428911591,36348613619248819020208302120735720,34401264526975211570229864594412521,41378651200962255605644569186604010,1227449845708288248637410529562708703192103753757890576814382592248694092116810415065546176786686856991723,153389468671459924728136777776800888633936424857385429170092966124352233963947478700664136302364005357,2945653665003042088581688901435088437089262,200727544564406592507241439458740343792,265862475865002155865607695309296112625,26611551471292768548348385963545586,34238985495089327422093531833013235,37159860451945310204367207345001461,24502874186638529325942269346518006,4679299414894255164648430386771741533963472755665552238654530548933916959545585064239461082302082618975917048,151202217946676912803764275549683267268583255426492216733667195517942280964748102777440623125340951546,150928811606079036313417830451395379621726666865191685012291931863993928178790642740926289546725364732,34401264526974473646414915732411389,369546073282943220349425811689477051391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 17059552110144302570331794680652275804711843856388439395045232076525111669556116786625725715017053952797998822114361971481684537407222848265373987026267279903269363540897815627385768175499210124468216153654306945707446129267906634394160807371429243152550865345266734522633265049601676979429489168566247212295695933519908847354624101841622120736097826769228279007752837054566849258586370811512896198975679781125128271048082538438078689465525123172270174635894227699381705226877843632408488503190754194077942753998605627381907028075177188460206774543901629703178459319945818531880737236183085818359549528385456690810278967964140147161416095419209068025314195300700250122890300961449609620628871596734459079647077414092237032585423329385563838330300815600781059478116014291703853757833848802742088527682298721176667081743847902273971842380855226588651811909856384044150507640409776287795670431351548919493901168646634664314557359757469842437951231385183326398427773580660564212703759974661170387875354920592753931106155697679473196437337887013813933158964636124022710148784503714346106710408916167493340738228175335377920677874168960613162952285748425160676942388348949037739844195114965868310714422962283008575822214540426816796573295086773379775565692421514211419445605189092242393947223295733866433976251716373951978210508559218953595112922145623306772558174280022777336509238991858729850960053773432437270450462655442856439835229481690824851380920429748801794772436422913162726206510518589286718974954508610992058476908919630159362539721232002192394604696123840531564016341400332042255216519569348887813197974357763412877166134063111662895920386510517337587380960125362900181672426566870471302335151532087323237269892700387170343151056816595571215352227274179904471588002649381933608886331243128661204022683360162915569606448555637298062300894517434754823774262741172837441133607372903577063204271887854365390319888561077791042301798191498552964033884362774797884284713422800222705143931961487964038276194594918060924920298522751028374171827538762065228325232417090474348746546825491125100214554656942992997711130963882905869864579404496870670148132694643423811336151609282691341418593649262215979687781228051690774306585384767323054268240138782507518889477146801562527324568616060197470998446359634865138139258157344197104574537312313831634334879039425190384785777794707019499512591690288235065367562765257724280118299393891298400552027275502055430071092343030812614998812063281436069032970287035411218135622879091367118955460863929747185046332703932967820206342074078468322823543314723352600657584669634180888987851815330413768032216240813620606534314966824532180163531568439809338251552038226875948946097605851750402325722138391759194185710082259298917316806536789136889547041199828909538038492951801047531841957481390326321815121709415037615942368157054459052778669399134340045194071260204797892756135927563001644553597476477683917121115947828597125001728131429712045135787346008688668287735836903394065369849207846217264855419361554007827962784507015619567835342958522633522321144713380990325520976906829513762787607950114952644604735345592364058206400254480635508447939604240723772100493523778126401460412518156710646939228360735460738550376996367931290226864284016996646203428743477259784032169356923424655531100198455460723546814327225269970384046119773421153027315626044196543600991013490648919333280528770662505515508708607200006877950678077581255185664329429213034738715078467306683717963429774923209107797035566103398423847053456678276014271586012708076835219200584583923231209483515550595829721235083059534211713718733360780619774776832335632254470130199586096208342187296777958434744685285999620232590351832772477347124076442787263330767960013367102903144285414988063194520600301398303854847884966460178864544211331696318960778160723467777719522329850789427066395861901629077436977033572008379791333920862768092662300894146738855241540509959977330469863997820094108725961022697319300579157479947984099475476056678469768510813874883563357527608664768069504137)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4728248039213607473803321072649480717419746307,751327671079381300143742187551609514912241527158019078,36348613619248819002193903611188232,1481023850745019875295676635358312045745161,196210475538831934647383962920441103879534943507472,269408099156990343750078204944663368059641247310124050,3666789717468756055520180534594975302442822852179804280407148453794838,7405832655303098032860191660972618321080153553078332101655,7405832655303098032860191661111268814701209764465127920664,168821191800840131848027118312841203506587338118171,168823689484307685325686379681898531267686674142236,38944762048520955777467757552997406,30506011845625926573037906215736352,212690516020829156466243086382749717537,3723878398533350242383841367075,25962752021863252519134941309998117,36348613544294532688325962169226279,180786690877146625427060645501893612586,40242836246231619401088478442165294,200727545010072261828227523482348885040,3248480403915305045320213468210,329669314529122175530854708355058373684,348928272010818129802198241841128772662,329669314667782341886561350289278374967,30506011845625926320798943149823033,38944762012251852897356984680977466,23366871025125746707152700604683325,341258444614200919313745958197302217302307576102360127,3248480404358008888690196354113,88431287059663199562113333663126607758584455468098,18323802805698902202341067436050348704334310368579481761548025947305116178371051956228763077383236,26611551472501694385977413647635526,1229689590450466052846207235469900513776711019869170198840500477313345398504208981679484010459273064158279,147926214596236313183327246690988231456732221527493875739168309181168802210681240409098727513207149640,19148843016445345784024781799429197,271177440806128794813758718816857887822,343612739221663057438500444930000098385,4282233123276535247531950838859133605558686803,289791500535351403996074101564446774357,1227449845708288248637106868974485397831309966950493818895646279291178753073392500644256541305372544668759,2024940593141255219774793981907663097202854128690561526512804940071480808555730349507446641754,3971604240612295381216374363228,36348613544294975266037752501408863,281815158995070158871328370235706610785,25962128096455789640779783964759139,285803329829580036330057194135986017381,36347989618887069809970807240135783,204715715923878005484186006542571312232,200727545634048443732645679314963469418,157129178440825475785569305188822543174088672089199,30506011845625926573000522282570865,34400789156790462168706140703265907,34401353679210074144911539691099254,4277165383049748672965720254040379848697743669246367599585837476718209229274341112282712651566661326566183588178227172475,10794834846150292915268020629002363708123714685,904032306555553959089378854991524403604803207920096388,36348613544293647100473243922863238,281815159054502161532197105640876184711,38332820804573446319995231850390909740499069908880600928405610210950575559016635918619870633260879033306687542411,33103021951285464729818228757009555,41965017434389698994899431035885241410077246356048445281603365106438444182,291120891097433160043116065561255810199,291121621264178891503251327662302106776,11240925983341441521007394059237973753093756058,353584464743682867896637870471059149979,1377018814961397298710094143134070100016189727008232604,271175493397689143943090824959410082974,27098388727737259745465289083917472,4437085412451604391172205089957,329669314667782341886993695853505942695,252563705030939839788697532302248219816,25962752089563983933305310782461097,157130338433510667773913501818234581623533955617965,157806500781585716889867646986338885621170610206558938748494029973647324565524620409244770528392595496966353928391941329866200973309450458289,329669314667782341887047811617607128242,4277165383049565168437334973103523455045491597370922438655271492308226821210693885741010730989023291283850092531757421750,22554663466326436531393935880426679,329669314667782337606862684192157209784,354245183993957794326849152608494523578,180789044280397931634582743388680099004,372202663164052316589805480618274985150,249905248999747460172139049569671025856,41378651200962255605622568215614657,329669314529122172874523561740882941122,57868744179562830861597193530148325863003932300853175597429772981887112388,37321971167507476194809173950993606,2504641069548526305335372002714241869419720,18724300374934072842790134005957139725822317466521354155913096248771782376954922059358068468683978,348267877318712142683245419468543038668,11280538133259982205459231384879482356524236259778277807309,3307908780684068547398826661071,281815159004973679185611412434631169233,30505942510100884899502292956058835,571203541923962552343289596565905581507602913858675057654561728440591668340505086686143141696596972475604,212686865157322237048653658938628543701,354245183993957793293813470082250151127,180786690570106061398862620982075692248,25962128092829455029901055595910363,455767690506018993347859678,2703702151933648721566110946527,1780496275981116889420261458594604222241538885316046300322711772358620333241794731957337789666,214361797395642462937626966592062103296786758599831743904039220313002257511838373424731366,14185327923602138917700712880346841482291570344539018729714212497577224704018375039763304726205672,135596185137043044996735733285714695404,36348613544294680064089377620137198,271180037271499730046202059476307809519,3723874771756449886640411514097,28315135193648142646317009315632370,40242836246231324307233082828952820,22068687851210498055109441380160757,30506011845625926320768148233295094,1137511577891686624730932940520992638815472457087587575,2776874275948733436690789603033830687905017,41378651200962255659681160933905658,285803330275256584802972368088396666107,34401264526975211570229864595395836,36348465030176330186136438178616573,36348603698803543262561294213354750,246647580843333732037694725,154206999769849879935613096073354286347,22124778550444591446594294754788921208657581324,271179956122054274515806374113321948430,36348613544294975410161736666748176,15482503024420169075136309848534820557633148724677730083954561920292107252418231211313,4679299414620781997039360870222921271636493271371423021999096637442699386872476654455251253009935475440948530,180786690877146625427060645504041391411,1644360053834124842595500277642556334314804,7405832655303098032860191580090577586179988845245466154294,38944762012252443193167331306804535,2901971893439053865579837921443282954589496,2700651024622628290324645054591385770300733,112497825749077833014115456616538204536096332409141925940467008,135596509754625869021627462265931699521,281815158925738261787795402014312207682,34400789154372610601545474997753155,291121621264178891503251301274023040324,34401264523347696187571032771794245,3724019843887875353464639591750,272038417400274489283450183,666178500078632335167611018203181119467420095294388873779600727394059072033061858629659256276989198472115805313635657,180786690877146625574670626888589120843,329669314667782341886867665433489053004,24503517952926508528652766669116853,40242836246230291289558373325346257,3169272790188170816862733473262,8511596051213531589175083988350554825631797099550599241183304653043626693688189131466446444008952,271179956122054274515680266722927711741,150208131370930466414766654577908736072767064994850965647024271733721012307135246769427967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6006319716947513504790812608302711091745419882266499139321935706369233984337696806853519095858064076072550053982340777816504018471128264027233740650780210054851838332593582663039963928463601981940896928019216877153464893974097233387617381136549873316264385868429921947314383899406779713490415315923835555452395452705578484751729799713948058359962528729799758827621710658259184335102173239112063663801953509711447884034276941860740367275263633595386073495201359556438138074200041536710496061275281760042101662056042133191153471882395643269412341012396245231244436309104673552979807003295522584093156221115452415957890840065465396777446435429572050784718687626648090282731848987597646087193454518995231943758694991006736079144020503103408155313135028013292910211737637173334268096457950919450267754739461920075772821819537192388585008450071336475852881581435711545938883416018037305199637199291642723785018500847376024342630941101287920150964905816944810006605523360998804469715297082618683580820056356369409502769022473373614829183218003831333394257316338228800633421460916654917657254971531482795793865489586195359594965909856624189763258113398999036132274216586599104746112201060896918821590369557935787450230696232603307101511980668535664277826645049866295993554721345341012150403155423364695993139490920161420338858180666179413201921331357064137377491395314499503103537649437256723460575984842034280281174883817884809731568125110264664085083017706057216657214474593993070566747005109780768200118101405275331924726402205009757281881224355670406271850130327114482515347967928076002743183735746705687039662812978021765996626067158178110893090519561142002483171208708071550257160042237204631647375382727388491599273363438909930414377797098445507715012042995177007448803445722722060712473884185614518582518511721900872857763045539271771632235809809006344169709701804555721110057372838625637313949824661623326849207842145122151509980899735005825627385288966088529717674449177213279848800487439511293257786724042448562446037045874679401359971811628136937154557390425642245712111766214492583028774334246137048898173329380086704801882728314033331227897494246155481512794726788154713215979471351749122150093249365546574387578750126393411670949839284940053983705718944373163660202191376606300489732654896967977615928615671182325076188729960867918309607379733690835496041949939163765984051897608941394676001538900342617954528972221680414952723015457851806306494412117490603882333810552394640349537498445922989325301783299643604623024750734749119228812290715319885426329316744185936903494781387307049275592411443306559558935537700525414927104541242280882318875530253965487130137247209636621693764242754111236067201727878373439472839912002058858111969501529156118262028898335986436435203890897565014143196851939376521922026773896494737250801855845815174403499793839932923314344624522454987046743254764470062315337746992484501712724180511444486703917895393437465642944136257075080031681612180879858527226613969931511720403211350492416132974453153076504663722087724919393480613922171293076757517821774332902569699658828536194627245644995585033987936804784549812270531869649571439211397195174852318302463081978473168964586028581846356308213227183685350627778656165049524242289720419547306273075442474693119249584790118106166215380150173497090484349969129035573401057345270160232510529543295632276471208027442982760524885121325875562)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [126832664776050025063247044228900576281100925306271076219276217273341871358896867706508830,204715715834702797636819731746839631391,157130338433510667692704632822671412320158199748128,38944762012252738377101307678594593,34400759437766595860423767918646818,287048352732355336938540216553862034850656945458777322872299803472244864496445180969409971296766531684709207453478907071743727143,957909102869360940312429130533429382574964507863979562,4199373110760162767775937893932,34401264523347696187571036262012462,329669314529127012267511116365095769648,2896650335486922270927977336381814061733425,38944762048523317050800976669185587,271180767418438420582623331999615292986,69726994851541250778529698726278852484948365072653218570185542134530245637959168346947405567731275328,126832664776050025063247044227695323642197764777920103133508090448360742848591308576102057,5051103672675887553964964517631,69726994908579254037392803112438110045945290027682489680780119397376067702359634485648255614070134656,7405832655303098032839588059269133716424428897701885908867,4679299418448537592416845206473472977910410073408392552003925714470651913631067362928554145199184223827761055,1388512247267139931931212791386053757278113,12387878779698903635285703240701186360399908553281693587714142019678872330843706628159897080779259380141844932547882273213492711923052994152049514495]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 857539283134235102090201141601293184663846984643000601759376521447449442386341397007608526211095420842319523640659116355627297705545229861478563786189670224719889342540463288358711927333657920159707843302355916540249034139502511882262063450965553868804090402787137056740398622342692193163063748773646247271869697100225416458721630765737436470936813808351170021273617879168124925386564935523687338779122775058978974413853185282260698744074731647123786974831463604589233795536221106878903164293014395917870785836995250143534277507942179140625447355036436552780951524099482345041925195229656291270713808483523828945811241836382516278678537244270534231027744983836266585336512873763692096788401175643450918773288772083021634614480821169414843193627395039861987801898630124199108501589665013353895475000535542941770874339322448472619964886600805117376201684782151865350179471390136643253206277731555127232929793263685285079462218707197260826230823972563775318031789575506578996411563586963683787662570472571364310460396951456590980759465539909118893386675330888043948601467001307938995568803786838508670934374640169273202585805044133446700535527435618555959991189507646834450991676470476459615525477728750261312134596457152795697434100716766033444147093397178529032576285855557523915857252824175208779967714516538666711703231382414663391202700854542945382294402169438489883001555055586767504417753545677656523880406081242135253591838567585839765541077421542594853888405311347906209342110079892564631316784992011154331901131080823714898470199230212249892772531065238562235882306173661813795452927137607099434304523505502378394195287342876107118753323242347514391723785660299355733131261574024727209014422231066338330885070006454667747884576846496022433697858681817046222282226478378692541392720142505793302669113115172126020893519186242915068821736767983269112071002328624221494338113544014857208218826996835210954566088906380646573405195405993360588299061408938656440198050677647768950169002338067158081594661197048190330808543398322186596999947749986587915323767251251197983236850589054403473051155348487418993701509796438053085912699861536082684706822041726575266530330646032702352930529475354877502516883271370020039213751240222496356111579485225498574991444349805560685633910579051310935544592882878787502299831756814069132588909063810287846161004987034367303755241285651145321041700735151624438603206586752755438975051872669658491405687844305759946218393457101066040426434420811487659749927031450215806877688697540094575826474311003836187771305818018531408766508645887211734002186971814411266353787780942168417555754298892930046108494788640418244162765817159590857859611165300051751403200771636249993828190474627868777541881785714944099324896252080275742653556591203195896329217524001952952068212852)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34401353716686922271041619294885906,4753998062509238274873430644827,4282249478101933452294198662470003727112935593,10055269136042297332835178984956943553682235712509858559064490706131311559914598861863394989609904785817409788,126832664776050025063247044227695323642197764777920103133508090448359266784786447163562240,13732644744760477662855892079464864343780991724931266287874,30506011840787713996911622384949507,10691910169163352806344408622477431478374183553507003209989,30830530399281401352353118770600199,265862394705648344612942549387177367819,34401264523347253393620483185056012,265862475835275876673440246468148992273,15482503024420169075103398953576089311791897750094154034286029156039445488132365555993,33103002145452433817909320525551952,126832664776050025063341410625860770849465418754494337248377129812286428890682976572119388,271180036974392908297564157524103141725,126832664776050025063247044227695323660158889239112110359217131913109181325822265636526431,19447578397782986851968986377711914811496241535,1039013189845401805318119786313280091276884089060721484869699331668002916910124248233337264531,1039013189845401805318119786313280091276884089060721484869698276952972414341479627682721405338,8511596058176178471361426161186292730217930902602138266317251607858504212849295386663129593256429,38332820806813738308767337215598049709359166651446738331125436876389818611229606326608080300076657196893537933823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11202352760802898925454188886190954502595301610077991907786768204848531125642204383300081772588664361719387935954735017159123895866435124468942619806036492009111775549730384283114311497178612709595102873766835655411299428770776286026268473101892469751512449871160107469022266767345025163428696669259478344025054920275470373391185092810415726098841147601767857608784974941071735716847850518158832842022737091750727815782665638962170179256104423730062740442296236501498753320231970371062052064647635191497460431623552258099655879669422958775857682585000616888728682462046993340167627605778351842222510787341841626514302463951458079773756414157617604260923444756098990320041631680783293798708562853758097085752742143967829905040948476132749399814001440422324676633437401110029397761744833346391572546940626025226693843316715162623656241219101106697259502064125167257438955660434985703800154649122913240141420245681045173646255650651306732066502396844101865518027164466379293518205099845863731014569950447233800767457693523215526032853229723223543796081821100597413759480299252668163932077587220059581197457458879536432635306602548444675088690111675453181539484133651247258689787784235494021287680150678645976720487416537295088934449159292477561298894774495126252028513950605530273911300042492973337734560667536765185404062683787085572067067839623642139440968440981529083967715973394431908026101115113146884123468580147708720670373421049922037655228841024733100104241486508086674028806064443696189060635895614441832664057369844313623184721870840866325280539044441500103331363842586097153062798589904251232289544339622290192250280741640231431197739060733385551807245680736480025876077022813623443783436091843460046788213426244021565865995689123322965704955950575064051013224355421481546295964065945710124414692233825946796505043023711881404427695963752709506538154900859603232216244638964727411389031823811960660379551799281548361763950954334713712799702855696489766302239231285242041797540342537689864018025067320434275613174732166174824079639702383773885248287504908363471467364769585827769506121034579912873828937178983245857548959285657314052960397134295170517953127525213733374162058889220648149118990284502730344516288909888328231098215030436548847712738148939555881814948913648506363762253935736402661878555884018227705393929412718858454039367340839741883975295585620366011569114196960146006739071016213783902548230632063532961067527188540328705973342529546888821093981406397707729722889006816195747882850118820362074913783419097436935935577285990675264196633866597120719181697773460181424690864690548555978071421319517715302219247352861444118996547537367771566890222173317289112811454669731692580007582155863119069387503617980049958141218028754580536729448913007006484019946025903392295612)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723874771756197643273661880858,38944752128075679929761952311548443,4753998060147964961446329063965,35537218121317955232211248051067428,4753999269073820598275452967462,36348465030176330186129841108851241,11419206704401200025327748303118594524987529771,149014967221893900879569648066577669926870840392742327209033470047941357339515734626492251693778541102,4536115777825355249546074102325,247185130998688381319882194969752278776343400315293937825050209305424103535248994453756470,484814970777868088527395385,21905774902143333542426947486849594,32291636405231357677767748917238332,23853123972658047144816119916894781,203386325559850936588295129537867520574,36835133924361464071286379633547839,36835133924360283479665662222244416,36672854840491326993900825301064257,4199373111055454801342875605571,3169277634155644652601455581765,36672854840491326993900826643241543,3723874771756197649870732565065,36348613619248818930112118437976650,32453915507237153225034192329906763,5308427139790646515001352919628,5437327665273008792122359421517,5427395123654208079483262868046,5516497788721093635854842370639,4199313872657059819408840694355,36348613544294975211994556972964436,24502874146737336648951355551455829,25962752094399687139728229582412375,40242826342711010330503845198174808,19473292221276414624823875779172953,19473312030734894866170728116918874,19472222525010833725941464854567515,571203541857208882403372827693929763117306648036839850905989491294230869906169848615783847210508125543004,180786690877146625427060645501893745245,1676260544721728072397509576487847205041532556463741537,41657524977319448158416254658033963592196535982691,32886730854124797821054468377034102546341315058276,116932263533857536659232071598319016421005533420133,690804753951345287136453417795261447367846056529555500444292764499925013941447922269449662572022101843478452615256678,904032306555553959089378864881746533872071292051987047,904032306555553959089378864863612351303845885512194664,904032306555553959086863776766251526758219632680901225,87588128273402520507124119655136813270384987553759181552392810,447606166683197760683615782468577704922341420401486074406953392747,217345736814101182790559260080943028337389495504615830208682004174361214493913573677931117,211377857977183743084694673103181178256184021695047657599396436451643300529763173171534446,55635704398676391729775,27422946905149825990960749471701617,26773830569670458128924066040617586,10794834846150292915268020629002363706244438644,4728297049179121278206568344148675895746468469,41965017434389698994899431035885241410077246356043609283158967218520300150,862311481966456641026256861575338835238032302225819112693119130231,137186810489,37159692092102476203906832300874362,329669314529129429675545782333893778044,388070205934956382462777983,26611551472500956498200064340236930,85177525011676074540047163406880776025350928694647974664772228,200727544980378624075911516424575163017,271180036964489387983281088936362646154,999834466600130817667909504981141722675341968474741392,26611551490636024402067829469485713,30506011840787713942842038577437330,126832664879801548590748746539236983568991186383426787520641829068830261522107405917330067,271180036964461581656322210144965106325,3723878398533908756912188168855,30506011845625926572969730588187289,38944762048520955777485337659218588,2703749302401941072917420939934,289786876145961771415217476801295686303,126832664776050021639926913288775650657524700360320287193632557928855986500098018213206688,1039013189845401813462401385352173458868843835957773659845337730320848067763884540646853286561,126832664776050025615845077649112407481473892440331138458559949035621651032179813214427810,126832664776050026941142135912903558507715020088042143113214694558871113058271085845387939,1039013189845401820701836916604024124727965324220966746441475761878519057254908569988098005668,126832664776050026940522050555130457441225024707851018239807276402425912866212060162267813,126832664776050026941061256072902106588331019042781084221193783125603491340827775014640294,126832664776050026941007336179567805308741685012607044959846508836758410195865567794141863,126832664776050025615386751970940426678884601047303659967155021985963686732867002324589224,126832664879810595068791974537639696368464513839788795762018416502728538490907628174154409,1039013190695334286055413731649429369397217705220319464889735421945621475884638947895727463082,1039013189845401818891260252172641447234282236999585562249108270369506417216930209695434644141,126832664776050021639926913288775552553864842117403838847573648009844653906751399678548655,126832664776050021639926916580186695970430763072918012699838333784533771714311082620328624,126832664850160583218461696246991551019677366435110850313572829573374930885881372415728306,1039013189966833451469440194756047366091174724239620667088194714795086272642467572094628633267,1039013189966833451471207365346770586648397555560920222254478009191738272233517149786936023732,135618089923703613646759004219776384497130218230321795700718328807450393494025215400688443541757729461,895967623866030263477014075295365605883232357683219010168628350170278845097977018948006153262865798240950,150928811606079036313417813262071516279476984328422958450836091350001421779130220354516309638085974716,135618089923703613646840523665372246509206416727012357438417211445959402029479115900484783887706331837,135618089923703613646796059503105157536668596614654793234460734446063759604199072773651600950855572158,135618089923703613646759004223310119073191818035374162654863344513321324839087561902357511649273944767,8511596055689562289316113882666704621669644243284752572977859791322960147362685306868100986149568,153116062330864535096850475397702646781135914872261677746791086678315004284863093345724789305630628546,7339766774710519918403699486974494606585733998519665575259566131860480912665816592716899431422539641561127623,131243588474137588948081533509767505063038967358431194638679700171765104015663882681313925577499056841,34401264526974473574346326309706443,25962752089563983915312908680469196,34400759436557670040780546878184141,10073617124970217904925578328764340599549861682157601645097885353256074930034485752394856932455598520505834190,329669233399488596627505512079257246415,43567289332104868945264483200309968,30830500683885788332508126117272276,271179955834848555524960163888471218901,84329853010420688360537216656023500065707003761417357958216045429321586357982116000266865710038738319796054072022,3169272794910591327533938547416,271179956122054274811332581657615801054,2814859607345034342104000622520375800077023,227315350220280950139801021908056218336,4437085405367838472092169280226,36348465030176330060011458282920676,3941850151993125098955074542311,271177440786321753299694849295800605416,359576863403677153798818078271645522665,25962752021863252519119547878775543,271180036964486970131641859677476363000,271180036954583449817358817478283369209,2069001871613459173593639282693170227157754,343611846874858987872655140025574595325,329669314667782341738987399898625219328,33717929835414002480231403710181831628402505828983896523018921474466214657569749675654190925396709284923517625690408939494146,2439314167963033696482458480210975667952387,36348603698803543136440712900680453,11062487351322253089309488979098320861083540230,45434915210391619867114362443504394,2204199759058689995364098161777173062427311748855398326028235750408273814360493703280080788236,2384862337841872064374719185376481214405389,81320617685376642783674172413066230431735850450808399373426087889706649973045685058112258556549823032513824103183,8511596051213531707768802212565786198482161501045907703672061562263585949854237719851477135104784,69726994888208894274077611261725421024996890498376477660166997201600657794211212894874982903862893329,69726994888208894274166545014013862862278853494753072255643989171854400949294955668967310558354316050,69726994888208894274166545014676430511570747618346808818422583615289707410623312778262912883839048467,1039013189845401818891260063453014777179803674330479953111693554909495459432922841970162899732,8511596058176178471369570994925039366830625893047368539660413294231219186459306403285539276036885,69726994888208894274114670158698112856020987817062916635704318662159500437933635780627367801760357142,69726994888208894274166545011473966263729125790349732877417092155792846236597504026136972923748064023,69446386386874329501188121017798287406280956554647819529992935792172888055958864088137302581840404400237256481560,8511596051213531707768801549903777093253010668028010372273049419599394616018236420565289014500121,8403950132529746254323440351421249592752767905951416989450777053028962157576666243523016231986752881514617626,69726994924876536616113984229517277488574326113400777645848027938283992607263374152122551368461425435,69726994888208894274166544109388165695746076748104751875269709068182645748978049110704935496532990748,8403950132529846386863893049419306204469027357344301635431136095791298427696594707490187398565882032596032285,556591670344896750843160806955573217938561059706004569803968489941785386117380966955892746571794199760763358172781343,67943319133898529155659278192818996330390754358603643049210481237336799623116096921423070249057060887301934127904,1075147476780135128662683937340644247073622797373024907235616773251967933851433967586357802172711681760033,22150490988255205942644603544640292,1486422505706690099261426303436771876248357,8511596055689562289326970826595943147427871806565381064706708785734883624278840304918531544292137,69726994851541251750123550785131191541747363348818256499713937880090091575812428410133471530353531691,379791034609791067768803239097609564107317176044884811189549357302018875118801981535028023955533487339052657152304757099861220141,8511596051213531707768802212309666705144230422996571060345375070864033077840102281280992837737263,30506011845625926320794541882055477,1209531887770902482595292760880824603832558032102735701238997184697653190053367674485649841151139702217527,291120647708510662520489239448689253177,2373971310124390039708249346692825772104506,10741033854918517768612084730862527613207647232101650668351,6972806996151941602558788765465315385570529603185326259716942393483973661398991407987201110239092414527675202,291120647708517916223070978194240379715,21073691118511576206150203659588008165411814802215699620388238544281392680929246507956477686731859566784140835339144205015876,135618089923703613646759004223310348232738488815812417324491584180182050754815153497223601029961063237,671146738650028851820603191939429503575133923487130333090375929519778046842694301528610378874697424865476070617979719,168821191800840131848027118312841203530778204543817,2357306247030429951114795391820,40288013329350044785485,13069553010992042246355860416995210182237063697913593568081,30506011845625926320794537317669714,8544987156873789288240200107986590683701241408929310820537998799398055921976420900864640856202068,34401264578959464535507890432219990,198774839040538521262847820946224116212067358317401,34401264525765547826800286557707098,84326770548280797704425623649104994157544284503777675443031058678409202754122303901066572390658719693288046664540,44715231907040337173341,3733735970368301969457898134367,14185327923602138917722425332696009813839635607936014398933208824043393510832617807953030229334881,38483200975584932310215812714081711749767733077112138146266334187934774101343352317374466249777235357032102599525,135891462873195829333356860450637869392673944491032122950408918430932994909634510882354656546052479846,163707095725272496357966734084392388259893162187633,190364379786527528689797573576860951731489330010994,131243588474137588948081535320012750870042362037118440243596152044261574108290231461782079189368806260,180786690877146625427060612514128763765,8807608129782867026968637027826152683472156767204442665448418967535596291398691323204341659226159353541270446,37159741618167118958475365855632304,591098938123759823873652313910069873485262021917504053053981663581705605564515084602745616238651719467807900950436786,2582563900555196551814457754810373152161705376441463060114254063581465292779498200809320166526089694108628740427332787124,3248592836820578433420333685685,131243555083038891640821503197058355486620159679436653129374691839925118746892172869535481626613619649,8807608129782866974004705053913695704367304819531324582505572916486727237098627499238978953716030317843815377,70000534789114557758391422743925878627492092434272824176410323900140717840314801635438406782572141534,9101605983893634203472624805091798388816242592535136200447904542789892501892638475723249181474573899874278375,5198841531126218976346728230136563358102510151670126124013,616655778105541187380070043206807144621328154323327985,1039008217341205032772743493852696251408609388854509802861454201214569129583108513671912987641,634624209985705973307925355343122050794873302269828093,142244109452965616149556444025493101567]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2891557365322910537916112394043984447304794349022130295984937092810020989893595282881882081484618121252914349190486773455311555556875335559512659745218523365946632437435061565443157358082279023641128277690942434977130779848970575864657721407907183380565944397028864370618372610156485765565474048802142249168912577816123584983161149748739997210267791805897968625768044587911176936586711826883745706098626849932014218986934047177011087891112011794989218776748888606239817458726905802981157469234178717780035742793609300762328456973605126107795942929810483605145115023990103696187458584528240413281267068917339792558737106735413041370508859718045359598802777368715305498694728535517474657064139894817147521892629273671701441109905196525421414736537792338149816929400619549459235946291035769241175677723610903034231710327908913958665609143086535174804452391696496590219972710510990024124146443142941297057752461393274397413565569621945793758967982677522423428867552099118283153548340690021132803935260393004713524844426505438507148446588878483763552058408387407952666417178915932618993719986464923115221868505557152775808785263279363127117775402229724725889420973334757362395855088454486364092827777540558197909956015932339551257963124662934807450791063052621787611703546713296621069404275470155146533342781417206834895308655593188896365499393174139574496598857998266692688070026859910292025746848148954481427926667706867510160180332277012180988673821318314025029974836923250927052941736946315992769740685867380631582527117201130520316707264591178386273690362642089095453892464097104676501804993187935571006207358210747333826969722453727979591627742481355859247396311810200452790611270627467864490503619009481717452277656538017494900398509280957020042010801837011192890695634757505426571120330321101506608256645112369999485351933559846533563957251393606173182816549766761300222151588489709717414652897587238785524528468016715423539752386662489434393034028922933451088798712595807552067370981391804512496600606717004439062731472840624421782110504109056033114340969849741315250161768059472231190891359504089733872535280751236555255448636756777919231846056811866854194180542862490473236901536877650326198615784601554421967938738067739923334890885837258931486545436601424490403113394066202925917720468865432772854850055587334791060069436067021856695954061814710489546955631321107693282136104118140493689001078130466601216528980791234088149231562200142580706002956093189360528259087289033243486817438332653042876669429927282423124524112622855193442473954451513711680859918615099363534078332014560977727275375555971026765173074845672135592389364827348375557432761709105283503770490085815770944372182962198670841602825158603776593373636786842954956288062199807405677617399549367162880049635172095708563754062141050472024231308086897995450331022081468603711367668705149558467855395453450370364533841479622977325605444253879552377528130718441603299334176116248311758769008548187595368634544289697876386356113724686334676806950685700646246580609159489852454022429405729272674567787305275092896938214606376520841703381335715895672523834070260599301332063611852526106988764964067488124575785472722852828956140138169829841440474388991807081874299213579386528299417027462263515862685457449433086889970761316595636497131449430516486412270703052524195593629849008473571215770263691290084327745014181676821424251731694087696588153140267468944725344576378542018690358919789778114834464025823997442568989953343369088637183199483239896855970756244446027864364626461208662375365694153452427577002344926782913072058526128829801468313402494916846335358592155522787657143994924994469512108741522702964641335823672445410138228013526924961401742058842904238963459804810003534703337347973268699961002123992141163649110772664)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38944762048520955687397951949020383,676051998630113588939690957393297383560902579582051562029792519286117261281386780428985271188045807817515622638099717,36348603698803543172465110799097094,16054320656095637907981559644232784568181520175029221144501012734816790868926379149771124009704714,34401264517302919443476703504211217,850780496270947030184693009000118460968403774504092543313112046868,271180037251692689122488069902327094551,1039013189845401795367237117481419547382529597039668879058452304469539069845548656102658383158,22068687843956943137421666868927803,5486560503535783591158812091441884316251036990,149835186243691509058569317928625077862329434337415853393054589415069298271797251505552461174594411839,47371563053654512606528,3773350051625434138254670110018,26044713632156326664020482336890181,149835186243687530351209334591611960073423533271238992361573114560087837365143878002115515910873226567,1227449845708288248637288994183131559931708666303342183503574317755627687114702179870447475319817313033552,203391599669690787708135267567518457170,1388512248159744229951967768179953634843988,169496124042937527184234211807626370390,169496124042937527184234211813264661848,169496124042937527184234211807627156826,1388512248159744227534116128950694748560732,319700023431101727580726954712731426143,8511596051213531411309388220960714339746622931720628123326214036401514802319305104112703798091107,129130601829,69726994908579254037163067987894634574158789432770962563380388281346511110782983435772212556658220392,33103031854804450847416890883317097,69726994851541251750123550785130935422254025417740207163070611193598692022940414274694901046056164714,30507190368170694063757051940216171,1256566527356599703372896557658109267517603726720222714165288816011823117374898412080807724362688587439472,34401264525765105032823350836501875,36348613544294532688310568200707444,25962722379003040868005932969008503,16554942617639601275243659607312636363545381526944227894838175567774687236221190270103841140743544,281815158925743098524559968990955740537,26044802865389366852973080413609341,1414231471250261778914014779947650832346261859212098812732767427105040715880038084872478744107598063830071110662243152261446176447873,180786690877116401986188172019386981763,1247607548387888486530788190520212176055125157948595931893000697449467974265075037311436556322364025052549,290170532924128617082428806,2703769857682865580741826780552,25962722379003040958084526076075402,19473014841702500154664995919535500,70348226738656473623795736074889684189116842262665762935494736034327574579944649752824261288828502332843898281358,25111423198109535113332885581654124277511383157483258131881361,7552964202039888681551870985883288603421395771230087880085,4437068485128946540528741948826,4199311454657918706149969075611,40242836246231619833434049112186268,3169281252668854067275066940829,36348603679460730058631039705062814,3723874771756449818464516480415,24502874143112625009266541457874336,2069001871613459173593639282677774916885921,16020941782597520952248718651984662534987689855231113567215671827649034822435608586466747320737186,34888131550802225155689387042217379,149835186243687530351224146931673031530920818234932425774535268910171176649334514688395258882672401828,25962722379003040994113323095039397,10794834846150292915297037800674564365531323814,35537188440981190927180290747735463,84326752191326328996149098851960625899395270572455505425328700615856901504524674896620715189792634170781991443880,999834471996911155712320305232785544656245452922002857,522114914923042623100260616833926203008482861007192680499910899192914225756628424384428397986986476124208556291988907,46361210279515511202246489147657417493568991216416602928411786780031600966648074616114938752335363421759094761979915274395052,1311161359242983126051279864466926465550610328681323949,5528167998572422696295563714955174985302842572156095662901060812647277566652381784516109388442082903666503934606551096750,105258708695825956097131514980273238888610954925605628286410159,239227959216131795045396078999403145301809566139699129776062419157660232362465042201386417,203420686194627156810208557132832044814576723282290094120349012821352748577562639163006386,181448059778648693757498328056246410675,1229689590450486424202499109988650058801161437365578336732302441056853684743284279276101885273269036719540,13069553017935022462891540099868034113827436979845639282101,7780118508980313275456053392313873323283025756529657739863756340804780272390553820855653296150805246556347831,195404791584025603575745941116536593848,9456006026617632002532508992797327201161813435,11419293828651806479085235473206099491153255869,26611719850481367213785215750380990,38944762048520955651366955906538944,163698933603524518418950028257717973188992988257737,315254382391991766578913300147750021715974287971799156098059681877287252600119064285821839697319356658458084172701130,30506011840787713996916020431527371,4922357908590208005375455600086,16588313339013466317258954493317347710626340722353949905763983679943231134996209230682833103166941,271180767438244252285369801768826576352,271180767438244250514482370692709621217,7798466497908066965409136638230096509381909277566949688479145301827563470922732041106677297593969881161211364,8825953877871619002610785856312272003285786682851815712733665422547448330630610947076358322491987546457316842,38944752108732128910125132113812971,147929418576790194548450858221128932408100368373527244415921646118351623451149332724967723667544415724,19473411049014404477602416855555566,2911754666534079754208972742127,10147009080681900193287676063058133255150465800200626293651892897690539074277946688649660836649252278673939958,4679299414894255164648430386771741533963472755665552336734244068224575896302606149095624296689121696777051639,271177440786321753299694869087009906168,38332820835931787055616947634450640107738375608093647273419068611414648621825434507707774199209072771090027716092,205447009808987747590284142674788669914502405029615530188301220964110538739291637768360375054859276047220821387829972400808820722627485212159]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 396996306652587693394309934374609031235669865648676121413529732457231503377711652761696367475881529331196791887040698860965492525001660642471184247668416876183921665435100036024582355167834968262396067406212484182651316061958464297331733229098009362314181498775300517878286549305025847545631583784713661666023909590276139633808033535128544875094595765517245066537045738210566165809639281885057154449962040503739226154459250624754600623226937722745248703860576351802179032826020824014888085461741881958099485038652555236080976517179220990142129660055883934124854554322717389337145513001760694457883703862231910946188352001764951359686680927220052542827478471589373601153788041140830336845753518041012989347889550629193691522326962103027204977438093097850470574880883151062972713173677874705982715506292931270909449885500793771542733463839610700548267077085078627740412349158364455290277675257550357657716384766028245578448004914332004869321504946951392857288949465290983732111228082241108607035970536010896069552795235487395881054395812836556090759949166583342181374459579714001577562325224175764984743403263846827974982517425159167239779820814013046986314118696496221455432947744885142581777654126867826964271994936377156786082982436048472765642202182143943744229876225226542288051552464232194697399285925568868772804782402594087435359744149232940359058169955509550599193745412176155293978599466450456644368652579574545187234262811419467995589615756366337564253057701762023336471222920515535536664219178443225587340980559213709695321868762821788903757891245787986768563430173036209709409854301559715142181912210365700971228741234193791021634798093598838788557693548711357507170244537199349415751722762057486605088698167706809688569673521536811126247748296369828969146192128012713747117609404345487506387430420531232032300263920118428331828562137614660873867395601626224199769233700134812251358086413252913428099600456952800491972927199221110755314032937779483746268365843535540035166459842623589303625354572877158771247095605617075811569614441432084645383303593058302651063505343796747780984918464435156285532302120286438303595916840695551132260697229529775863524909862854613869994893904358664760655947772982756544275166598115845465525812595740912179195733799998878989987962775312499870372455792855985540963000112316888916712050204622294261264177809322720695631492350472967753506592791422172918751644924046328744720246083298313145435403452856699389528131656979226873678888762782118778343388213897113663297268012312066793998944422445744205293433161421562992608248550614997792574863914112731902088316441997505412203968698032185820411132920655668197031947925328949760596715892799527998116031491917529135055554314047235808524054326384197877285486011767394889241186106914477786513609727000267151303046054230328339935816753792693269442191760602677666720084271041131541526199622899793264412488064672920885042152094772241579611863929007998779555911284818542487451214547123128202326503168265579272482939277500519879800685104426345310590343697282553091318103397789302972685702278290914749521539325159114710495861950447218727905683526006301712482202110856723505164337350109795438328560214562947178923053508205771802963013615775210208918669400410285392935875268505445417917416395972696109028)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1003475371490564865583771593801418120058263185073893278669379008934066851853993195343256744272708004585011,314022468031065674714058049519055823567971834582590007588229853537668047772643544574214287769130744312836971236007476,16020945858659373650888858518418507724977677883578036016547948351705468436594912646844063542255158,16588313339013466317258953720281310365252050616949115347608759824410162464660302761447979341127223,69726994888208894274114670155495648608179366062625626656261492403863296567122667842200905706482277945,16588313339013162760395112299787576092285609373753402628908859878551880291535916977645071360400954,16020941782596671019776126412364350069122764727410169004750114332233174077939806874190278251617851,82372764762458499750593951795289450714440116775742094357013967324898499648697906445558030857362839397758304099900,1414231470754379009014682013753902433004333295907054406956408224229257272077772848124263156799012154841284182475297569351437962550849,1306833841974327220991909158584722452651587,172635677521801406469727916627671017962413829285571101410338422093882137508226580117873170666063413020424420237744901234479963717,343615417034572828358388701245549387334,169496529740660502482443517802074086983,348932491227475346269392866984326143561,30506011845625926320794541882089034,250567915559458273633900463311363874384,895967623865973225472055525124156157453346972756244375526897216888267009642550304732881088623305436536404,5516570333273614863008625335893,11196291815866810011968004041531986138970037846,16554938541577748509902753210768705201852041234459623950258254676006977809442935856370083252248162,1039013189845401778179348871327170218495329168697744253278158115893709413572110119955117219430,291121297022968533017237208294028418664,24896644247733486843408863216819381188438979689185933962741668874510867295248357353703324458841504177700729161662350022520310645278711403,27748455833808976500777612638625389,18590801185189015962662157601670711050810290925973286898408114952346666373325495855383572466179695,30830500683885788242436133570354800,2232718262727469141405095549721086356496851733334713989189054108825043001670567417934997167735,291121621422635216531779983057375403669,204715715923878002532706965746575613592,69726994904505182084790527183301993680825940729544598177028697692310057647993831178458752642267061913,82523071487756025077150348113268313470171349458663690168933381847431383270592755657484495676939607105503255174811,27423036036831769076487460338376383,126832664872390854879344830458791235410077824160121351456651735814924651565752136738381507,149835186243687530351246402534510339745129450994611766859463939835646578781371187915843850264241577668,200728275761249002707384825279825780422,30506011840787713978870835596467911,34401264523347696187571032771698376,2384868321396153479194634822201594236051148,1039013189845401818891260157812828112207042955665032757680400912639500938324926525832798772941,25963197756447100751516811624718032,265863855385767855564563582384811286225,34400779250852296318503275804761810,38944762048520955651369154661359316,1287211732447286754534100815122849225521768033678696150,2218308390974234217938745242412084508236670342186424973158684703526414174033750734131732988109904294065676537444655996950179580321500,2750813291853009127106128860209564910697283645409417364023383328921677652765266708398397463189790994466412428481065411933341999013607,18290428008263123664376132473147808266499268224651372018853291190868652155930123134486219940503273,82523071487756025077150348113754010340525754965172247963544665400098266817990223717783427413307151077874851749610,289786876145964189709578563828674338539,13070103765463135331502226614322835946057890073998031691502,26611719851690145459447255248674543,285804709508816567281951479211538980605,271180767418438420582623332003373391614,285804709479109633116561196501484117759,297767842768886324823052404841415876352,36348613544294089822331009730649858,12775265998220678804257770508992953493184820728499219537792,1039013190634625883171482517543267316905965847079894252959766671091671946603864800306342764466,1633829685685033891208933369017610060642274724121631894502481834663500893980153595046419570612,43486635129164976250902078178893749,1633829685685033891208933369017610060813926199146901508058951274045091175231303172700290752439,2177973983284185192088931761632634967269304,5538217972777890520593948423167696815438773821993593463226553082086714779406806465954828314526928876131656961110596722618,364890610667298150696040607894729400251,16054316580032935239796356873245199582568936813575538193479294238994007719729121371829365860016060,3248500954916242623680628400062,2020866521188689999126888413329549031185749128363735708084850515757159896437019941178473291711,30505982130226771093715440998555584,1666183984494106938949673210006052249116609,4398208346085109197883059684329042346182343283762971189329524516929940675878547719857208601091965668331905958961666432962,35374374528327423139978554136731587,45369979517295095393905228162135093070521682612613835136782543587262894609389611371362121815293199332693959591419984166330309,353595011656118440685056017081438379974,3367464108536527704703445376969,95714558099767467838023178846665711564,2373971976685786453786828064611498833911758,25962682697221200165817739172126672,34400789156790314666822140180996050,291120647708510662520489259239898554324,81757177277072145103562739208472829911,32291161032627871301385623163084760,1862167349004541543545250133639974347382746,69726994851541248896458032691906447105834669596940209634188299684438177003169379906515246927415713790,70000534789107595111590754935876500086549452533252701786311426335494535983428054602556931074921963519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 306768275836324472038958449024379970871261434981733100788119962685197978324201346492880521177147529601674809424828812761492689783165442309946696534765433371540502431106799415224870788259951427412546703784159418886191275582704547299320056091688188325915107639699144762205634934230349480292424520923058052092452642633786361372123592583602709974405995532972928767475476199536909490148489878746641307072596833041655418647387173893509868902638869698344780263935725078947204039497235853736536262373994621262676583798156715850649022864021497021499310439016881644869623665744786888779516740262897447614910980500799640860035108691534878862003541868966013242968431972301737160953951290770381785018876546721368464433053019258302653479640868039212235253529443815680730466299278879929820454171592226354837378080511695321908872338986506965568914700050258106571645930253528346072376202066953250599293153530178962982193235887906291554940732622536349296539549743081377732891852979454520573917431950900146134542458136682521154833930360830340060905196566591025082302785024870042769511466172986502861623018600882349280310432215433677054758422952676619154168278216697204643269807919692982869565388620785053624529301185404059762267428608644129870104267419141917375074551857270363331749091648625671449236949422179229878452230976795293155326172887153245296777106422603138680366719789998745112879011616388279413878312529066463670090003296511945265516354014405711287171656097265559525128566344070376141574271145772468065105600325014115023553099084160846270747247246762234501876776083915937193834773893990011502760004838563162336106296881621864060797551536937255696048713002239813572976607987570584010291510588702973853067404650686365382520250247511551480352213022001215835417579033916972831074860355688373643500418420763844142022636674125949840785261961416207785217980834557904359534047817500480115735465979658710994493899489700326374356857051788320422495289527030424153294243258597753930919902696796987456091131796637392708653466151916013071429310852272534542983460815839500297239052388672040195844717748426051543724142623377024249081452499985668183315896459017980853622185742518219053966952270874935689924783985770726315160830350641912529641697865297502936888280706243788557541361684669866674451516377775096076645867238607857347475363692883159003530723336610499491938298412459148990988570717368156737035693881107009881888724986161372546325711214516750527634029327647804827225285183655739732824414233755050759529533411061636642531083723296401145166412059613552127497458255765706320400210248148021631975162940937526444222604985834994926229488657483209931549252223122185566785098184781051185831529537995668948454522033942587650609520364058970337173261184066893714485654923156393319318672926221270135770915864525795265390959569921213682124022547391950006092813121020905069477387235164600695273039841071669642344128752057421233952233694389775135881078803125221659706976101495072368984335920186223937492894255323369454670343545242247372863751305951807962673130299736536843758973010435555250898738503911947838963322455871107523142031117888445406899488812789387409135689925173469932178620)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2923872924840597328651607569360796778831893,2700651025758472938690081447459029421301794,329669233399488596627487493281627512867,2020866521188690003650238429043976891726183509128577148908454568174464445112409044852997726255,536890667246692792276201094090745986244255085721416223221834007920254638045965390315517090573604644078847811066634293,45286752244305286728053257952979657148488089522398411131815759499299152504159336300420888045574425647464513141302837578407991,126832664776050021639926913288775626107662300631891789528446495909547343562214845142114399,10294171510061119205007246996940682880193322460606086303704330850597651496762249170295417934360545094841999460,4753998062509238268276360880231,34400779250852296318503267751665770,1075147476780135135625330686121835079684064952526466595883264093213203049946978366796684604414292092100715,126832664776050023848539687192556097092593944951131454963189978572941780987005451183956081,4536101270715826118770638823538,33103120987695172142699989531631737,1595389806252153703421801825166832420255186735115378810,271180767418438420582497224612979155067,27259962848024734191457989142908310352735955233120592974597800303937167317354296746111,4199313872509557935408318423168,199442100303348863672965499147657478093773074075911312380825301006207472601462372158742657,126832664776050023848539687192556097092593944951131454963189978572941780987005451183956098,199442100303348863672965499147657478126699609838748556950765667523680791822045790402584707,895967623865973225473998194016381886524266434060466127836418270399083364535866141196793870239963331797124,609280296867214286520520758347308750096193409917421613700238391383018471420435385859648263756460360573061,109371047835208772397096444738203809311918012191807994723429206479994167028677278412786318317388406918,109371047835201809750243920168015367007356742218327418266860593226674406217872727906046537674944258183,3169272790188116745079097401480,4991224191936219435176106052381153280788016414043517859432352902209687317876450198629292439753272074705150089,7339766774710052663082993387537059977597085157137583151745517523684272636814800069143571034612811782445703306,7339766774710052663082993387537059977597085157137984984336296886670045062272095097413989336960561300405067915,4991224191936219435176106052381153280788016414043517859432352902209703653425932658136035060385514421892522124,4991224191936219435176106052381153280788016414043517859432352902209703653425932658136034322353608692785586317,609280296867214286520520758347308750096193409917421613700238391377573953549720193200898491107731679846542,4991224191936219435176106052381153280788016414043517859432352902165085827479388952346221003207975351693189263,609280296867214286520520758347308750096193409917421613700238391377573953549720193201636523028856633925776,609280296867214286520520758347308750096193409917421613700238391377573953549720193201636523013461860524177,609280296867214286520520758347308750096193409917421613700238391377573953549720193201636523013460786782354,609280296867214286520520758347308750096193409917421613700238391361238404067260686459015890775512719663251,4991224191936219435176106052381153280788016414043517859432352902165085827479388952346221003334089334593790100,109371047835201809750006777969257343439129268914589411393139761499279831645934759587697809450254573717,669741501052793603087434263608826733371542,30830500683885788242436133569863831,13350957987695533416777822286134680127465387439417209678362688643311609959009471322621723002642585,43486635129164976250902080594813082,289791419692917496797961727574533382299,84326752191326328996149098851960625899395270572455505425108006290003105570603023696816143320384618956718658920604,19982779980898989064813235871177345133434019997,35537307283223929161876976973848734,33103031852387927499872723498967199,35537188440980157873470171854348448,48103143319400040726611738728298003473934766618056434469944751449881850521665058751707426689892380911859042197665,656327998529500117824541037935620041781238429784547929495670156207740150663036037766295495283776170026349002389299362,8511596055689562289320638446715777417990645250363786325223848024561602181515246722760999706927267,3046582858441140134506466571730522580911697536178241745519017370287878663249580853150108093793955504842226009264443465892,3046582858441140134506466571730522580911697536178241745519017370287878663249580853150106876829563782632697185626757374117,371897321587053239075496407681948557240197453146758025576051925083969563384953155720179420847568446100844723434528934,371897321587053239075496407681948557240197453146758025576051925083965543363404352247582810306669020581085215029567655,157130338433506683903088477199329891199830707314857,22478475410926562854264863452671210965169744754275101522844850156980934945459046502236552955452476272902962567681794631639210,3039141143522154155689558498146896844256257073239084903218390529230011868176956862151387631373652518665042863258831560710655824175278,172635677582321656373862550504060631574805913385137258588346943059903170540505239841782796657211363225152350597282457317957279920,2572472058561465240563868233973846107161251146876381358651767423243745676336904554938995580602406498725937645920098295986,84326752191326328996177617355993559121895353012890635826941185481475989834841369193812481920354818145761886806195,40990312276080236364391274519924398317469199498327317998410120884643298957416404313673383955260347052000470324645864149196981,81927092120364849942249887192136539513049156346798231269648903026102045838796921810768234790101734682322272854199,7339766774710052663082993387537059977597085157137583127225588869830050903081247634738624096712985827508068537,25962752094399687247799226938990780,151204420699615930782215515031688855358837770438806190517416438824860757535222871079567131628871459031,8511596058176178471351476382850819287968686887938398378529309500657353044224462051185892995997914,719028062773864263660384738301026159754430591894705271661295962954368796421914720581371908700691583049952,3723878398533854619153827799268,16054585470772561354117490992489420448790714122660595668824939426213576757744238272940542408106265,87771946927969566996806082775840560203514350716372384270563673873664866449272618570536291849562333481,1113240908809296664700783603771344785360269463977625959365233956871860023015292454174061633327429375336748,2572472059463287239878141964620401404276777247218484169663842176464799447718594329340878694345153498202031883795331916087,16554938541577748472847473415730241725073461953829044352868321933572212697932064562280781670621590,329674588094273242559072313759453454756,87771946927969566996806082775840560203514350716372384270563673873664866449284707828732435942286139902,16021728080474286197297507914141522628252364483989470716214012515762001382449329017119533011411455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6403277234365613143473049258335980369134584547539686449024670843697653847238058154322610420011486541397644824547836405409136889182768302307903325008931350713026642903206395613575434433890691740815137324121716720791432829085502091712435269160714810546369485552824949672421927893959548024537817721150638242987871159681994969483187266066246262239182102912542922740994912329342265667731935101120785050861073001831959454146150385767637163397126430631442833088118743785507453092999696168988383250237781004041164412252276815347529400399127952501820822311943655446495520012827063913664083344016138455011341464753347232919203940896114040122888758474869441450251587240598574202546349080097519419309095601178418996253975863095276838342722138731014315031558364802180177939452187614167368951400557407013038817142738999042663049613517381186949424525213533447898476715154168884869824415146285597959344557851301544619542314394585079928439762060446384905089044642080451478528286351896672921381385807923203339218370706132089682125020564713431235990936618482658550367593275652868802877524660030388185000940838390641756208372210888366258887199538948697983052320619830510509254470300580271535138589715003171100031929450921745180106114492875053491843843957899347638806664592568478154573093897352863007737214087604895296620047946121363073651102300940667511251605183843068148056454675956083833160803137944338770531878825460927431230180363038963936742653403050980654238630636912929479268136747948101381844272014487784031703782994079737554617307229609557624327090823711270596949149447798750077885510623655667576708489554133286425901804375364782761595581938705916517257634462409246950774898786696608342769541320189214507610616307527097949904373689577836873753426638226613191419603668405787390544744237167045839995804195975750930381177735368034762655725991122701590177854752122815802269308501363315689181244431295523736455054038579329450622604440981540944896770915081575518955809898217680053451837920440678927497813668790583682758101123322188555927299757706208397492023091229414413116067574147539292422386535457974076102073372629978121880324102533206529020055515459734750042283287151467128424957063801957047684422928482026350824955558136340192245858766178572870943341279873287685079869831950804178113466617283763453196005918605935243076685234184451395217837142368063930262992691229561492626443411958644160148795030153492994080402971161553790310082924109882521681180929123288339715523160449194857135017831336264464182732104231610244146673143354294614538708652290520617697046406413781006037048371918092021915251242480259672609422023722238971979348061974546356205420948501785402746734946192585743786678230344066831233500278768614734340354298589505147647730024682762087726348452403102551554772378329287955993051985175161580348158268002040094751381263092831424280899672894386279265601919912571237809663978565020071396030843345344057371740769014791915499359154419387472797163521764444764414348812070815107964434135312082507871666542376529617230796931399137649730728445706493451022282234550780729789930172141037059652647649994062836106733794127371928541636158332384902253748)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [126832664776050023848539687193761349692583893545514596587881038171353837650292604317835871,109644454175802172978515328483844256061212950026805009487303154860100769359293536079339148287391900267,690830155861366280416619457732100703474021970716986174793157789503902555680403696427699329974478319074629364446995201,19489287279121817907780141515614234726166327876912034889590550664981550176533462754051,70000534789107595111427735054523805100371811210595600430131693573444987020960671541611183377764950788,69726994851541250110766919750185144390965754807147359970976790504396832127719514559117809953684955909,8511596058176178471351476382958665658463324031732599118738825606637729480695565243435402771145478,126832664776050023848674493510722270220640387516368387062992406426932206040800368598819593,8511596058176178471351476162021902721163830914436410480612952236181330937975573760791316778820362,8544987156873485731375455276556989844701004302275651925512876266982908060832687144976523477492492,70000534789107595111427729625886198568785355964147432276161225457716085934645476886853461358877451021,1077386947982375366529636767486732625097994391842149344786688205111540799859945516909658840225199824642831,690804753951345287136453417795261447367846056529555500444292764484957044833509604220221767644675134926697983721448208,1238648569419177269688437019413561713292630562742345517886088903204112782405457124517760704416515730514705,44542281161911975937015570250867499,169496124042937527036966644749698605870,397747367876048603838522164,26694136973138362909997292354872119,163634827281844225438047583332588303963491196748682033269297183665347810849286100445406015,10981347369720773794089182739551515489058601904806444603048827799149007949336909418269161688245067,370020072515253958713623582248325084151291085160712867094763904742292123755390,4679299418448537592421321054952050059693079780368910762888420210560568088285579412729703026011382411421655981,8511596058176178471369567792460799753133711310970567731002400441856623201958725323846259142927294,10981347369720773794089182739551515486447180457326620421201501549379146063420193699939932488967127,1388512248159744237206703908201325296886755,551461575724749556018438921243700140799736720229246558858974355648375282996733365956179711722860249457332708596852037631616376362075062898145627116111242239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2511603864881901766101016494454940258922107465077825546030802414385838440021135453283296905777693218132433859317642490453062295894711653940201047342048632250730591494492539919419406351496370026531030106720790705946125274879931280369339937748796575473318930315185394138391154766122161913125721596685336928910522547030729585046150421296884271290895186725404823401929332046624617467389829692769986881276603245600450957553246587941210223451819571026141658288565686245330423726291196830432322447351269648142020033415038678162585706301509715219081316486636567807725801557933711639780443717126615918953940988376785586105239403395380000530702430084261200402617975517227843885778257025789080940650551598991173799352481808543876625331614890825304711421451543012986440012994850959883659953431505097050159651166740345174501597718176868265571146972768699573992364555186040926542566902568089122658303254556093554924390001354572249016256072006291401263337509299264719184392837856070233102034516000436559017166617516425421123153559590703330872550316897884759960068600656250550176064596613738783826257464974492926057983105227522470779729229215334965446199136002970361771539515993366848533087311470565661034212595408639901524263593275243551957243690852906986027519854626949083515244459190008646574914243205065863425303553533437247546662682573333863538093206286615266462164311282682755803325603960439813723827193697234499998690169967691880792961936297604440095553446781730674578132570230812188080280884358911594391863002873994731438626237933589285137592352374673542099452935162639961210007809783634740607232414942731656978532420219537722561752081602117744774153080234804525908992446050024433464484093017287017456549131717481529432779141504693588578643359798745851125982301090716326541424044129916341462567837594964096336522833389615560533313091287022397941368167964221928000638279222490045552087441830146631971309698821861177784772948819650018755036601854726487041678554980998767475742055547840504931779663702663146819484271370240228682425517210464885934956885556706393742190594195603867609335678815777869019972699229791429502342462561953311620640817518310073144469398326885999110849117099623444917621710341826544913865964421743527571645756115171018891822338173203525573140356131950305213911843002475619531051356324660436568142437660904541630850810246150688112888006795219471063601373211279884191609859971566408391481025603041210886647744880650525364194768707508431492881626017126390991765255965636132023666276630504707883555017497260296755010299037456634534426900602920882141518509278784946954831262216640904884352416429171100992958889704946737031669621033300065403434236966780836083457543208179508835539255840034236703205636404781225678556246337180407959462932474128963189264623799066800410901003569725946856178332133813131381389802565011816626525601867238732569426886396900)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69726994908579254037511404969864063748867882331996744132223378582828768371850046982472380510172718228,34400779250852296318503270167586013,666200294627212588934008497583835492742843786725271631425249509962596282826719881402042201584163016113900805473543393,109371047835201809750006777969257276035969984985303253651016563622996105380505709302005664171696432449,1039013189845401777274281273661650129941225099150241982562295237136361336681135517480062657891,571203541823825910959784203812096179087317560900140433238367649069015494432924532617051562129310856881508,571203541823825910959784203812096179087317560900140433238367649069015494270625641706581066568936074618213,571203541823825910959784203812096179046874349488344601792227199058385494475770840510178409773665890706790,69726994851541248896458032691906271856307903990276442476368196880556286412559647469696820397889135975,571203541823825910959784203812096179087317560900140433238367649069015494432924542288901075091293907035496,69726994851541248896458032691906271856307903990276442476368196880556286412559650864222008927510963561,69726994851541248896458032691906271856307903990276442476368196877897587002361593109355763054384620906,69726994851541248896458032691906271856307903990276440648465234260056255079319944957379384384679945579,571203541823825910959784203812096179087317560900140433238367649069015494270615738186266783526736881624428,69726994851541248896458032691906271861244819445817923979292925911745055383622917604141115727719540077,69726994851541248896458032691906271861244819445817923979292925911745055472760645504742613615982519662,8511596051213531359430912193836214826209460936313042071345853791510783222587687771295796443587951,69726994851541248896458032691906271861244819445817923979292925911745055452956022580241805886269531504,69726994851541248896458032691906271856307903990276442476368191435373801679621548317267553830305899889,1191613929833443381265455751295104262232571712432823834998504591978327314317942071259679218097500083823986,69726994851541248896458032691906271861244819445817923979292925911745055472764271839155320769828988275,146827716497110888954863642907464170364157707509643197837151197809057983043809566059183783557380285812,145734091134719382992677391793905359681481122794196591618938312505853006544209878097572026968868758901,142453215047544865106118638453228927633451368647856772964299656596238077045410814212736757203334178166,69726994851541248896458032691906271861244819445817923979292925911745055413333478546990242325298521463,571203541823825910959784203812096179046874349488344610780463428342085771135735432750336007504919217153400,2743954517935371442171003839437403682271697357699597353862896747678336785334356218916594085969724025659031237559673005433,571203541823825910959784203812096179087317560900140433238367649069015494189496011754898078220500944921978,69726994851541248896458032691906271861244819445817923979292925911745055403428749306887585496930821499,38332820804573445018276267602974244034576340344901787467152019342252963871601229190391451229420543844543021294973,571203541823825910959784203812096179046874349488344616766408268872742346344773904785335023141926081766782,571203541823825910959784203812096179046874349488344601792227199058385493907784139816721363261605399340415,1039013189845401777274281273661647317652522086952275643474835667909029946027642526678122603904,69726994851541248896458032691906271856307903990276442476368196879891672414664771681605687609399551361,1191613929833443381265455751295104262232571712432823849964281358235883494502195419128091618839832758953347,11062503686205093260427672151650747020260320644,69726994851541248896458032691906271861244819445817923979292925911745055413329849113074131242554860933,69726994851541248896458032691906271861244819445817923979292925911745055452943930370206300039326836102,69726994851541248896458032691906271861244819445817923979292925911745055472764272282201457503506638215,571203541823825910959784203812096179046874349488344601792227199058383500309248705957628044237720256619912,145734091134719382992677391793905359681481122794196591618938312505853006544209878097698136555870332297,69726994851541248896458032691906271856307903990276440648465234260056823056114698329952164931241616778,4991224191936219435176106052381153280788016414043517859432352902209687317877829570871202972317873765013890443,69726994851541248896458032691906271861244819445817923979292925911745055443053711191778378316251243916,9559873434988441886304861275822910465419129749202884068340065798276284948914252884628579871496835701890196877,80118163882995619851628544669875493381498831760809073424764423365202655110221263500565314778245416161011721938318,8511596051213531359430912193836214826209460936313042071345853791510703990796477496654258988230031,8511596051213531359430912193836214826209460936313042071345853791510773319067373488253597250594192,38332820804573445018276267602974244034576340344901787467152019342252963860704882370426049702864732564158100383121,143546840409936371068304889566787738316127953363303379913843359628424230459400692559807536949805294994,8511596051213531359430912193836214826209460936313042071345853791510753512026744922169198864606611,38332820804573445018276267602974244034576340344901788069999054069582779491483194696423445081950603080888423130516,69726994851541248896458032691906271856307903990276442110992787547830800280267870830979123336024532373,656327998529500117824541037935620041684893983564034997851485471026750232634280152549746928751600725796883149472507287,69726994851541248896458032691906271856307903990276442476368191436038659096173663596056159341716284824,69726994851541248896458032691906271861244819445817923979292925911745055443052502413532716276752950681,17756431249282410461685892213808063599952633864176628425844607707147744524997919285988466152809882,143546840409936371068304889566787738316127953363303379182512541899443053545010502174474623378847278491,8511596051213531359430912193836214826209460936313042071367633857484892742402922820239917825762716,8511596051213531359430912193836214826209460936313042071345853791510812931939704800807764847863197,69726994851541248896458032691906271856307903990297397487379530598204502870220693468484484453567145374,199442100303348863673235105199159404450724039606091068925010590001655294634188503483786665,13384336861194500267932504262433116124404702699159818788330784478130895791274214563639617193616862,949761415137564787449334042290409616912842781928554961531201220551004456182124724518896022536905225217504,79967857157698094525043617911680975799985991419901483476942393416728893872323145637614958793652044171178867271147,571203541823825910959784203812096179046874349488344616766408224271251949283527621713898477825412397377004,80120842698344637043001120590894197584841537535720208763756676572311736396930720563479684830213895776194695112177,272038712037586768789994508788507154670229129336865081655092509296500303668029572678048433052787562001890716563015390041027673498253938100786631350225720377548480940291732770235901,272038712037586773289622295919793527516190010510698044261812102786228781540818167817750531648597057244473271799579939814630189790301059545467788645581790540889304505445215908242943]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 70124722716537668417895468308254749996951158764071847844356423816137790525570520710293942331782936350689992971744751109973238297044714550688682622195357394024556158723339493938411313688423773491215320006983059180629628360396808507819076615718042757955074429478095186359953343308968401552412256194876733672647891379857848741469769399765109096368504091163191420503979250297969599989498928845905673437137696654581156628542473699402378715884438167941390379390003008232415213810193727749865260938746113262745942887254933966205511556785195323068755364848564569752403975097710731483553009375095868411097927527401060513358769824605079711213227658610005840931169668309004614072424081666044883983466203468349670569802511801661985205041708054487324120464656835475406088145241897267942396312978594822167234278379840982679160035178535968146350876161565793397499114694018182117626558275032922777943507372697679084303637511015730552739237701660168335571139266840922853929823034533190565205210770239344860508037244327296515827963282018037694293043672826240496813400132592261159835228933750073112842103294671980685225265867371308395863320134382791999548325571168621624900389750871266560737892131237310032449472514035192701038989429011300937862859175675016441399716337877443729613574432049595555219497459362980022522720672872710860123862988498707366502279558366573317807501039010828342971450860423133691809625010073096959770900556126825679278134068075667582406880173143432151941204397002767657454971225955116296027069002061385361425552958415773901979829411608515969095671406895540855663681894946383704782427260239552633214997354712559621181694826097279992178873808016344372611316539682096206466230353117940739963221327444973776372840177862296505455993842870519250827328418154751425713882257792091649179131092253045358388050007383514137296481189816125723954688433207021495084448905575544977519832888845278967757730932036619638224563070699306791005341646326970485567669451041188013597098729345558061711632271071523968687382363920562730374405946409007519227522518729968584121179724312718028299902935180724774405192897031477241340152757763643816784404646692582367805212273461495479305382610629966274999605886108049054805526528605163811871723072915477114588711017944515587142878463759294381729280746105284385959574845237167227157816711151864912840294606051076245430779834240508781384742943863870961929439899967685360933231718302605640437500060172415370861757650047939771023776113885843846162634982331881342859556473760612929588605272979170747389975195732466689558949073556092237436451518382372907071419367254725959208376818890369933635136134401283595702244753445195423040224225435069586277431965382253805502528950798049414277609599984752342015624362190196710355065569944212635717809427725602330483687875566194069464223949591891226299149119789310572792516278657656705886039404135192045215950650013979228741110802884036834812073063672736072078114732414162147738397539796046833072061113250121717877192803434476710792211576589119168759135349012538299125262450032123668306046184467369298460)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38332820804573445018276267602974244034576340344905081087933380365564288580312571839265455528895113237481975293520,250567915559457064708080848682189170283,571203541823825910959784203812096179046874349488344616766408268883628723386813932939025742647468451014254,571203541823825919911845396551307591502866052548999037544429721201409926758989359883604113407223089178223,24345959509686140585078796282673031992772344974542383692720081689328810889546484000421,204454532787254358300064830237365962194797491618871446376499077782521566024473901737122270473675472440014599002916330913348560555,571203541823825910959784203812096179046874349488344616766408268883631382086243935616163010559951992104620,571203541823825910959784203812096179046874349488344616766408268845519092377100935250328728746843611178670,330047522103732358644606640,8511596058176178471333382322741044259540622627444248286454425762964634303535313710833511298082501,135784726042896173477346177436366336917865652304030561092631200959330879016584231415555783,99639379003567082704651458036363521303041468727147718940305164,116206807112810798459761209636097855650988275970286317855699152790205826506825033089551887386068232039,69726994908579254037459499355838871577671363059470890852371664419689457270468848919585037718275598193,4852120689381622572848586360347061124767392590417782911383987118367094997272613204878556171957359965549604749941590304632,74648442579278458097683008069064767359522108022503937424556780284372746488451939308444092131268732794,571203541823825919911845396556735566838312696962499939182391917519287248762445410433059418816169702958972,41038433662593503814848856095390820336306990457387266627273544923444209842269377418356633747489125598490928457633,22561107407027448315151164681074277268238390575909274699672363013288914206366509977646066321188739242194683212999153082804166,611520041609392090732110273132311938433721364764151385795939697118096145457235935245658747205255205857239,2754041431521905305188045476735350478506662781556796374957726253895725755334334831447261868035608650592565185885990135794,41038433662593504115258703152852072589158830893558328243284622984503698048084676852291263107669219599064420689908,22561107407027448425236857956475479274648561812245991763277551226500325954381923891946188776239342454325841948746667754891262,2754041431521905325346296137191736873888341231269356078962146648082341852966585866752742699601603626278856227909410072575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 19307654917550341615269258327664970390145493090393576529192559982243175123477386994789544178966665393408327203417119587327051691014064033971932651456539894686976440336855135299854760842568929033593566558843269033292593155062254332442829790614608082655721520936989031247991285029330598829475512698405086786088420044846326180314966922745677411785376731185383444697064948624289030918444042905603403012185503348745418237172902951936748075862971638536431233104449894304163295318389296871186639758513736105126655427592805004016205528555526912250254598948160506622892216978273224166963505948431993363980644263616319752858391246896826823441069415863951047477712784458576793026847904345360295504305515577211782268311190006372811477985954801467303029552581857411371628855846802129122128189525890140170024630632267142035279065827298592521581218846898442608459722784578135059731622961292817656752222238128970697139888158594870061671725464452711292599004317123230396565373750172325162972886235686755280114336360725233306317669670487526845082740103890732137834956526084882606436579772121127185571694371086539241501553396896705633560553124728375563802925266723055399490048545072935203706280483703451708709785321056265853606797650548444526061822801884103635353118804694468172649964926454271001099672954675440363526064315992104594559873221115153615760853126125672087356658036633316446274905897608961080901325613418368282772426829340276065557040973332401694242681372830577109683456725128034936977451382172314875395376239260936384466856589044950650773833411353052257675793644690615737579224084284623175823377373347619743027628705914542078298541628433604379932457181014231039283725947659616358963844983778923324249506459968856687168033947644947708231546635163871864469209858039032376160367762888765975690770105811357139063074638661174801449711523894351186028265521278802024316798783074617045646516839330716295460447859243667830163971258579991333828872196853501011236812072718377168391210343918791761049746654692852136251028838591252455860898949236468867369119315744408385081313758363799254155798168780129130648755964173347683230544749958105616021708580447986966425487779707131185269743883228388933135216228256644108079076251822095405096576697215770026829771434662302867000206450358890109175318102515035645591257117148845929074548236557838275628547856482645021456676471014059012759454208267973713599498111616331932559866041470908554273113374987173890586240237213526778503755892550583257636978869337891946663083473548890946109422003904069889609701573986605814419462015228580849538252931603175838481441751457611729044722279470402593506963473616418831434805846642352082684573450939458272760875196494397894048451669344864621202875351695707564739399011391596108357132535221575805392639750625535402850824213689173859924651368317449888397002264295077509315270306744155563017483354717)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9112358713289977472008917825405477560068985285781332453368767652070804551087719013326062117562534,135784726042896173477076571384864410551932662729390699378383520156657203189575921971603944,571203541823825910959784203812096179046874349488344616766408224271249290584097619036761209912928856287721,126832664776050021971264680865522746913333505765034221072969484679999585607054212158564844,1112348475743405453124321754669288700639775257892486140733289661131298763391178708179900017146,184820591878368857499650432797151908264468338544808225937543160812616797568136620096063184552873852202534489263148429147493214719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 37849931312635638391432746994778617990141338468468515314067004932169250325585627726822726200897674348596529479504069092426767441136922476518979054890985521158650234481037794777201819648579094570713027825403652011590576215114257844268113539602998820358128277896998162811193174640525749841357652960242867476364692707508776244271476413174702457265072480706964454467174349003162615278788062430084892190961693979043194446705945452211368076144309004932635220012021287497044886900511327853030704425837857458870930985594508514616512100265564700079518703600195573217657268482299416349130286476689391465255163966479368077595702302834505708057275367267135538793226550103078269994218882516183239475596186194142482703808241654334582108636422316291007151695142250185288050470306355042969565153209832030298315776503782151158452388493843283317992314966597423086101897061452995862921381507318915408470606292853292333239298172747829657528735740478542370786727975016086869549085718384940929420759730609190015954834038076235521141911182527161277888824901014642226525944327660632471111204810598390003351842376111000292893460322027106714669443729701955324178318110531519723493439404299154697763850534666170892199421681002664785941668852781949515692026049920233177650714532252121047157143967333530982532223562739656940824577286640451599427998908304689417209882352822167561406127982872853117103958764436653368708079135379327168188062219143654267287676377821961868412347453795936622580063613982531709223789516016420431957879767458554269821624718356863610898163395100493956293807798576629087748019661430684407106258068056368117921664886263845088712983765462872787877871360510535539956388944003617330960428521942417714298935357992350422840442986660749129989861885186035868260259932344228957603712672511615819240841629342747053083230700657709838191041155385409274096099159526587701711615883751286223002214808400907366497062688513993881606308780773349416400718706271483619636880668152517793629679781315602626070228118144095528179001947129845592769525626645254411147652919488892769053265379901382081255969312373549518878607377917975274233145667569339225648649206283510926442697445012601877666040645628473620838510156939374244031487537508744649117733192620794524234402554306002467927781794546168347155979676609951617811403533845756378625202269627526702581840216140373796167557743032606838589046709423379447260111682824041250100338573386485929145406194178725379997705194332304869964460939965338288871634577237737601699188295223299092731770378475516810878799723077187901033691462774361495244889040108169670969797782042523732167593489166484125446575258039546914658259468961578256010549431941028641125488134755432287141708593132084804536881216528883484811533213372968311706970492987259668992547565365924)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [571203541823825928366522570381767048077191799083555785233237646119433331648683319511664660409585470909157,571203541823825928366522570381767048077191799485388376012600631891858788943711589929967008159103430273766,571203541823825910959784203812097614690997613338134179359587703759475057389715775673950785975198842727144,8511596058176178471333382322741044259540647147372902140676159496517068708482251610659466235718377,371894766299277471010935108313395051314995955583194082850112143899902015749284995395325006515139219068418653897730794,45397310339267269410514539589037481849975092234276621441664080065906007776450623168733369168953496641993091164908,69726994851541248896458032691906447105834669596940207441355915422564588716416057299812937854544358125,69726994851541248896458032691906447105834669596940207441355915422564588716416058037844858979498437358,571203541823825910959784203812097614690997613338134179359587703743139509286628510842600750240271071029999,45397310339267269410514539589037481849975092234276621441664080061885986227647150572122828269527976882484686203632,69726994851541248896458032691906447105834669596940207441355915422564588716416058037844843584725035761,69726994851541248896458032691906447105834669596940207441355915422564588716416058037844843583651293938,69726994851541248896458032691906447105834669596940207441355899087015106256909315417212605635584174835,571203541823825910959784203812097614690997613338134179359587659141649110846009985860631766455840650930932,571203541823825928366522570381767048077191799083531265304583791897699598096248914564726760583630533274360,21073691100041133258694488530908045344649490346312230230352835798122851733182051171199415999941976875466089242603319967460093,80663382072424778242595450537156124062224332225123521635271636965156904818028444381672509952432909054,126832664776050025284102927324993364840109952370784917611943597368483174969866983823223551,8477342088241495263770360651230154171039239718500407090418081486436975156582217088030339769995606664956455691,4679299414620781862582552197628703659548652448465995197313742469197619670136389246298411539755960745632836364,69726994851541248896458032691906447105834669596940207441355915422564588894681843465076264684180581252,211377857977196408066011852857530009124247172299405994117368211303995957160638602920700815,573444380992426462627966180060990031941452610156562767969269562982880518660682829052803688699296212954000,69726994908583730371649804366796297681933832497866970629750686572847317477196697762693361047389186961,8544987156874335700921421812632884772091899275622176062956848646673653837765533793783975426239378,8544987156874335678689340679499534397440680390668769996521325681648859852950326823962312299359124,8511596058176724861827752964148861121106214749248900054504409218788236343368325210487018525666197,70000534789114558244073496138784427027737992435696037126900382501197141915158986248904750158181411734,8544987156874335693510728101876007411657766471780822201739883718850852050000897576975192893270936,126832664879801548590290427445895422692481847126947453799189997613647071789928644543097753,1039013190695400984109833125501515456088265237008127454602565230135067293491973174994225179546,126832664879806071940306141873755963126862611968388277403242414918195747179032319067532187,56520026368238612753506156760149657405465365149479913254478597725794686148653727550006689394562460347495847406492,571203541823825910959784203812097614690997613338134179359587703759475057389695952917286691014604623031198,16020941782597520952248718651715056484490148872668910736484037937626835519429261959330615884098463,2572472058411140162796010957153315353815351296835433222083302113823490582336766707037791266706435599090808087168122203040,8544987156874335663866138594287786782362535499674368829762096634967093265332388598028098150181793,314022468031065661589719184203565007131249380105435447869432250947002693029121020132481927152575276710310018528947108,1039013189845401818890818136000662013472321506299749757660283783548573397637130258685683149733,36672904358092898409111822608214950,126832664776050025615386751970940426636978233760082139329596828032661729617668146565589927,571203541823825910959784203812097614690997613338134179359587703743139507907256265305290852908676944079786,1039013190695334286051438271818975129338442935762935780026208523144753891861483074347935575032,1039013190695334286051438271810747204498566768304487166084362503681925271789868991918794451961,38332820838173445675561891015106351883408951026763903306375747774844253692135848984151227194834108514303144963067,131243588474137588948081527177498052838858179152491908069856171853302035357000262958359900532330572796,8511596058176724861827749982553992802751512649756047604429218906387395290680285761289324039613439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4076887874876551884954484857880682144734045595510639482650201419809878329048343666140562946000391695653467281731898203341126343112934115570767194269406887735940118161202432746008472622762240010250918737739568005376528387922302764204232431763054838315818726212564342137991877121074883598435226891540324109183184713648193600069624527768450242268627958190112325229470041381540367632108877542373832906346976202332969947638171989157367547622962021308043239230020023497405478656538144422197866085911979320821364682939059943187515368510206378945360795912737720354151251540018684037860391771154340594263764130108062641099220880098393418730561487771713349367561413553966691144176178514434691639209728634841665025532966583329844965398968276199782929222349028745128902416238098511189396067418316984238402415346798984645091270447412955835154703982362769670055291379716509852388206391423723858927298213256623429365557957180282535564422672449053450285312206255716077356721719997569993096109462865804417474822732707289984277674130572073319122640314833647513223596784334198073877307866842419586485129279707776982957851347090992942588962677038199158072443200987083035573343854293484188458021905598337012667481862090130360966994458284176908500197533079685137617443243075763714565793463555812585069505859107429739583671824482443906729497439963652661759254183574903657479150285716724677064868798422877069134537926273830717624869454292330769991203850173387124268637526951127144036161908387410619542408399482862626699399670243396974308201565215631572461223906359403204981795103954134206245361384508201755010555273831704777254936841401382826624123292322841468178774294375612555381120870375369611920915444319061600606850298139928148419733250538117778955531665956786898458747903080223594992954615365167548798832261000723008430729154839933251630357608064690678252601852561424728477387709960414121616679104087168716486510149480419703424684590443747771359778536684027042885848945942533262602298208661079814700126761667751385805208475829072429613299296430333801393661487682262149157153782768565384888952291589354427379012382854823366016385793068106077573801758215551564515063374106847809701666670929439027049677100202876656358787300188995228191398571261368833372006971322179159900251499775233527393777273133979843815666716793509082159033253808207391608761935681039138382321376157102157514307674804023754259740324980305332822289637418438870435173851235561275448963909756942387119808729127227189580068114990131849685530821383706969070550696951876650792680642097528421215579786887062232919976884907911411687650053519161408162880224673111945410158596034211582968425758130093537543554849083887299857489337107580820525776059980972162983737753703545606703330131010548431731148628473783512620088063456668802250620860202360418313298884657134170946058716820941712260940449659582665596896749348936588490444070787979324970668828461511357651368526511990244612841268449600637485358901869096262862164740727495404410193922092775375792)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126832664776050022412976447060118829267251513663542329392282245134931862944324237607939073,126832664776050027161377933652026715022363546910135840678645237798828317974073572696632326,8511596058176724861827749540842226608155430253931672418699589949516440882446051308820442831236103,581529036347038422503894026,8511596058176178471333382322673641100256815940929775434365218147000540899219717517833401127775245,571203541823825910959784203812096179046874349488344616766408224271249290584097619036761209932720065588239,31072203005199794640639762457097234476473621434274884863519297778194511655940911159874987884024547281006966186747979756579863,1311156974871674152719625834640851638056286821063273497,7780118508980146393299838222081655421365325023101502730697497496548100562746229852024611551499616189444893730,126832664879801548590263460914397852084700860688090768761005051110777294457181966543465695,4476672895275012006217856953568,15482503024420168657217640782321246414500848936293154695068228798156040217534276938978,8000294376115193258416963826360145428188358604578702152728879934517774155402756180239599978417864834166140131,8000294376115760638139925426063968270716120086188568687828896200399113260648072131169017404352123397021478116,8000294376115760638139925426056553053434666836146369579549864833466939483030138058886010205752343095234637029,8000294376115193258416466503160789110102144404866098047091559608880023202778320696755333245803384502275386598,9761701313195568179326613514609494116209227468249692807243944508878033356925992561700371726499670774933204199,38332820804573445018276267602974244034576340344901788069999054070679039676406374527890860248117099207799905299689,56520026368238612753506156760149657405465365149479913254405031952791264673207111274369848913264676877634491231466,2572472058110489899742979556995611003985533489540067166791117651138043424460699605851992794585382090642518228587878919403,3039141143522154155689558498146896844089370861852187862010856694303403709239810275832414098374523116326446978046316065464087983795436,8477342088241495263770360651230150552536451052369300103824799964939854741895196286762713536946106417671154928,36835133924361464053129043805252849,1039013190573947124877168659060835372215748029553783731767584541955333431534994613300766026994,1039013190573976767652013412006863806387910253658194168883658945939727532676500639061953850611,1075147203240197562319322388580859785022992229157138572208497471094464542690851969315983702756388684016884,1039013189845401818889272144818980927183936120986599703958934735138807231048773853259552107765,10202053047466162588581798726782357636098844886975121597413379199565219263253529859587250018866909964658650359,69726994924876536616113984225762673532989459255962718694374862393271915583174308703658952677696580856,11062487351322253089309488979098307658351160569,46361210279515511202246489147657417483124474743562185366035943504804885092257371825414691022589784170999133557115045946699002,5487595013402913651052333469130535866471421496170180207504018373430527820619358752705438621559572938986671079986154286331,7780118508980313275456053392232343931221558631608075598858620414447776905953988929406276927214886790428208380,314022468086116362373519010406994127805151529781535273183562453446257045869913041237367008608822803473451600389975293,1039013189845401818890045140409821470328128813643174730809609259343690314342952055972617628926,571203541857208882403372827693929763117306648036937930619508781953167626927254704778998234249585926679808,1039013190695400984109832667175837284107420741349447205603436267014064333570558663327576337665,1039013189845401818887947009520397138936748647861042515072064122216150516830182648608582642946,126832664872390854879075224407289309044144834585481489742404055012253779968106602363464963,9761701313195568179326613514609494116209227468249692856307751444274295583916956016937035508964940628996762886,45286994330231357228949626771636827743744719760860473866674312211402040613119039285865866597705839948746615347818608342445322,8511596051213531359430912193836236218973958691032740166235600490343336896939980869252833626664244,38332820838170985018496510126691417993396745488079647695907489410334794402440395987406954514912086594785758490092,314022468031065661589719184203565007131249380105435442930909563140079112396357507654073600765973472556507171974655469,126832664776050022633832330157416870465163701256407143870717732244384675431382781798755824,8511596051213531359430912193836236218973958691032740166181142019356028893627111893993146030337523,842213750053762962423635527261585840542581498473656897086323185098534311121221162364242620773965408349695]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1943526001647959941777792833546973939645746501260674829967432923282302522525787017014452223017543943613369725646327734855751870011754279047469322620317457358706275590969372829329375644367915505475617902121776670124615906257713298581899930160424587902131852019408722252884243684377735185649807249308019076443905353836751618932539377073243836460774056532891906940447005954286434186968995284901179562545923709547563502671081532030427894000056854022512397917030216489475232688436771542033532839903424458867874835046048374167239814284507047161887063388789600556600654565167614231652130639091042535661813823930684092088595166978516326926827337293530334666929293686741519396065833563455193244286907727236081868803057330163897366480414985555128641941218853275743657551381131496131288401950076325580271017307917116996707071948064200926104531675297804617110301262076509304583834229482734396640014482060528313706993347466145730643175983959796056729490420361053127861001122776629280667189634525267921284014566504928727130256623136531729178737386401320411280012210091373256487617736509926404468034027780036639992891771445431461919176369225936986384160086100912025902043664048967027323556818792148565020864772791346204916420644558390028550178904608660307177016336075927294158746131774650818316522897425771113679691004320639498822472545164341315204542610435150771847059700462976224674712526772889344134489789707255379437927594063739329854904971692608922041980817381984090770417639588263354627018390715680814772493104436189601660524323411252360998349638316911340482668749754304041912183763220109051139371984174839681245364980582150714168665575191034618349189670548481490289576852465319388540774989037486112312597252993449047360638009917033850372778470647969481854007436816855987409214622339568556545099867560723438567410834126483183426274558798721637043524121266883825178265881843513672498745736300328593389872054859995416808806197542378875464647393378018408754750501858478367252762895004081435921400076384539831263851206680419687233454025178022547843824580469283752635977653271705526719629809860377516488652961671947601676883085220682765987454869753904303967551827478279595141691814233151120521306520132364813493966466945782806286743764777096583933366392734714977182876873486528035854088594850033070936094273735328113126147606887802923691460661132667601658345200856725013264900694247014357773095781476777774596342418516712994804473710350628296336576096330797632636991728624063263278155887975119721414103403341133874675834307254818016928486694815838559132689789610563221699498546887458249497096845167618713572519558488929635507323561972281658302017468663082966022084301914128746249435467497948162871942351942654138252650855962078868019630282406423390542566866267662966611079007142089673056610735918561028938088965295665058833980951834304445590694245923306428312549547352509103901048502784473690906904760978658257688377842887258402688158481102369278380639302505006727890708986531532893708774052)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [82979367633370022572212405702540780649899761407862473555045383506341560245374606608131006077373661388240660311564,8511596051213531433543279047820246040708924784222892071677556550801400658260746130959414044241426,80389975731826901752048887758766421391555186046261870080852345336453985069839716611331918464683191834,5528167998572422696295563714955174985302842572156095662901060812647277566652381784516109388442082903666341765435130752543,69726994904507668822478312919474007483007884324618198985875996358630253025493525583617423085513322018,8036990353971668531920571210238274290471153123367442508398642275762451676105781971971497275892778196875193892,5528167998572422696295563714963337054258799990527149796364228454504291077167887731984971685250784380793845782647773703718,126832664872390854879196550752121906891207155577142743487946731520600678417106066882014761,1674865130926463712149167772621077966095541258002982180552123223014524353936950350565263413072371647320335361709896419125188616105514,14619200290274363002274099406746042826430367651204173772652868588633827164819610203134189885304364,15482503024420168657217640782321204508133561714772517136854464824660505138916751420973,197994413251135728079898039485861137550301137710089859465262967464934171500322245022556515149361350719670706234453635965225571155550935297582,16020941782596671019776122547332461162527341210132385960810950857884868840059673355987925625581105,126832664776050021639926913288775307330630137567416460385111775853292921148216857914879749,571203541823825919415129288650788786612071181519874639298285150747508082284156836561979659894894033481506,38332820804573445018276267602974340379022560857833432656394175313415287008043943169008739642971549711091055570728,8511596057678855234967018155882741539275803083948148478243552026705308945630934389697732348587834,69726994904505182084790534420749390628942848588724108533038825483698615265897458980427133754590474043,38332820815772717277543742690333177260328004260368466804126394792278894488323151020401365699016910401017275854759,20989897317846464539498307259703405654641598453510586128758536217976047191966009558201328303196042910941434604514234033190635971385864123,38332820804573445352044621278169601439887009258277382497503364864462818787281822355785978262442627896701014355916,52175932013131748743104360365445945157001078096512445323397146573532136316027454277953976648561229401712055095763531267367215231725258918035100407017455,15706505880298809801448244672437949867985751508436539692768317233435862138594154173909548286528897205610372534883818165039447056740295115767073931895329242536988538323852868763729881313279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1527002370806374833489967754101918010873577152681504519689271131252522727791488368933160917661895939963972327403552219146648438007633728728860491005865670571715160514018281767054304214017658452408135730070769333457641074290453852121833726643015756108098039329566352273576795350488875627606711352775955455791417669732777706034778127024394045734063081089737301085269603244227372250086359349509411508231616675297412873186232793381753865006303145243495359981178564984620960386585826454725675909395217600278227266290515716915111032360199936086500291098304824192722877380861500711551956005143841582016643213342273433563734343191840752616875602121627228094839661155939043029133714339621955414783665424962697160838474695573157218758502048112026677203698371157422611689569107778494252657915662351925584582893089180218043770790571016820936525937090484279659012760785923122456803132062584810646492597158319429518436683307414250422450295505775398127391476602418309618523849563203869465266688642866054772781010119937841960776624094914542421282135407946963322322296257857490172369002142364856459490730388057142421236250792289260122453221733757376213107212411500544434902115074386081888962735056722666396244181245267968258947243259600102481240462279088459725491079116255538104374825481180909331327991211204274058244298118915651089197918604334467570401266415716814776213442360603851989673930619561184544927766573485237168761033641356230224644091087676155402990036364031002571685950721748519861100356235084969471116095859310897418358559541613944571873427368646804468333715217605642511860057382004268885112212398732902281963383503831516030250162883397317469918197290227274958238953151557995637622229881046950358596819948222039648150506632220392796071169148610202217479909232380106442065610143439683192532711394886702948845598234018733756986416223213037622707060315302367374231625919215189090578354632273836903298751224689870913332769874790815415707837427857844161983864937442243022069867342529722983048117257047544263214625649674959006136246323115121675172564261873748804678666931767594053140699896790601031549283416651471970889130411012368133427606614361469287288134229929095907635585262984411544551232156629266464855664712197396428458249501587258868384763981469834099356506552317944232576875766031119515068517428256323600742549644077804516037634151323674487307302211351847245104510732272078445199223834902784137826644173497708934094110301843144096461266407162619778740330403354777684943447984475848085393030965822025160981216199411978381202871964398638151450449685181993339886226062621095791458775377879711697668649168098168758293351926341229993409826806004130234311125311873507803568514192981772265137719549048750186177170515745300839810354402316057229272018250174307049235939045336853177981893477935588255356459847644333773835216867542968444206641261120468940155799765812066196934860156206658044419233411400803599037320)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1889953982473165119289262790810693909684272670260317033307429788166565568715010482]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 435 s16 12288 (Replay.Compact.unpack 435 12288 38967692594186575046256396908599157902845462449193155311993325583927695207825282078097755464190669645761150077560172554889264503292808120476682500470190608583761204372542855098059844193784581890798094391486229307914499530483118104513241675676712107839794585482918202669415531116271376351548950893962087077865540652930686125146019218839104538085316072440086475962091944988951197642563006908835043673998569792554219231114441972340309877875313737981697558690611855559126963043347415233046868766194694074682780275879122938404328211625784708945562384407732549804644469912458609055367819757551137124757512846604427379323131595054365617361236046912079348420331333132023772038072006149415249239968541745848924222423256813042613354988654127559054817784529357489692825402438419517349403113635929354611082460355418335247618971419288291832164886979724594420066045959473708210449171421932404688709089285230186650370969650531248797867051767450551456117800019064405957350009377992758130415356424813598428915206542231562618131073392411153608178226513016071703565796861791157084724928603635192695398748389500077557953229110611990551267142257874063771929142875937677737309096651007159105228542307932546024946351940988466523027545629233952465080426370075290639220040575294331646427025440539149901994545356826275360989264800078958599695804489910793458910617093172789268179825379962521206648058816155760312948625857155247350474695765232780371866593862525038585193860918944465416663512790728553744224161553135764631957007711159899473354664672471489598196676704039940590982937431107491905570526915569056661405093864813986659554119305727039498564974210562070144719222700028524125537666232607261280540018141687956936072630336693977590508452367852228113627157263355765855485928826820148779762929066741768619503632520719882921023509986377549029832261176122703330901760739932735139795007181904416068174186713112943013142696843921940373755303993976090300735755402215022907973758305166057932720916088134026695776510305454251384796258146505618647065661909575563606970343924536682499461342199476675212756479192275064787012974246678733294681504199146804912508317363115868101775543545190274377956976746592643523640447706780983394561840749812744226105767655738391504401281184340319485506181416449241664761507083647828061420218424749016743778093499492266735508358472829288380)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496453502943155911316234229267366986245920000837943304 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12722
  rw [show get s17 12722 = 61514547676923695490278496453502943155911316234229267366986245920000837943304 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496453502943155911316234229267366986245920000837943304)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496453502943155911316234229267366986245920000837943304 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496453502943155911316234229267366986245920000837943304 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
    exact eq.mpr (j8.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
