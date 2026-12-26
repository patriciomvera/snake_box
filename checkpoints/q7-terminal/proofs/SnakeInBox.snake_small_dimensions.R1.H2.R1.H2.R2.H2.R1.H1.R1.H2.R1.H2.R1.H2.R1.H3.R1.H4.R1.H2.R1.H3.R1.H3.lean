import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 4374789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4309255))))) (.fork (.fork (.fork (leaf 4374791) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 18143619719177) (leaf 44535120011273)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 61028197326863)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 683387633859443150674689409028))) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4243733))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 688339998553290462583100424198)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 65426780774423))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 18143619768341) (.fork (leaf 18143619768329) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 51129237069845)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 52231030431771)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 61027123585063) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4374831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 98409982107699) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 100613300412471)) (.fork (leaf 65424633159703) (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)))) (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 70926620696633) (.fork (leaf 34638576115739) (leaf 67624193450011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4325695) (.fork (leaf 4358463) (leaf 35738356228129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287557) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211015) (leaf 57729796874311)) (.fork (leaf 57729796874309) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (leaf 44535523123217)) (.fork (leaf 831958574674898568059919368208) (.fork (leaf 4227409) (leaf 4342097)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4391251)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 68727329235029) (.fork (leaf 4227413) (leaf 4391253))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 4391255))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 119305132515401) (.fork (leaf 52233044189211) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 52232909938767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078)) (.fork (leaf 4325727) (.fork (leaf 4366867) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4276581) (leaf 65427989127267)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66527500755017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500509225)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 68726792478765)))) (.fork (.fork (leaf 68726792429613) (leaf 69826438324271)) (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 4334095))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 66528306159669)))) (.fork (.fork (leaf 68727329415221) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 70927023808631) (.fork (leaf 4211063) (leaf 4325751)))) (.fork (.fork (leaf 70926621139033) (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023808577) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4571525)))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (leaf 92918464454791)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110512261111941)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (leaf 4571535)) (.fork (leaf 79724056485905) (.fork (leaf 114909770817673) (leaf 88520417943569))))) (.fork (.fork (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4522391)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 120409073868827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 123708011454497) (leaf 141302345244833)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4506023))) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128104447402121))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4555181) (.fork (leaf 131404458746023) (leaf 105015105871919))) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 131403384741935))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4571567))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213631667) (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514)))) (.fork (.fork (leaf 101717107974323) (leaf 4555187)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4473269) (.fork (leaf 105015642841255) (leaf 105015642742839))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 106115691389111) (leaf 4407735)))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 105016045559963) (leaf 105015911211163)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866551)))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 106115691421881))))) (.fork (.fork (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 128107668906181)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 1134023805746833191920087416906) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 97, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587979) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 132506252353681) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 119311441764563)) (.fork (leaf 121510599237717) (.fork (leaf 119311307415637) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 135804250415303) (leaf 1163737994057486516208356474966)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 4522455)))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 4456921) (leaf 4473305))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4587997) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 123710025179297)))) (.fork (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033))) (.fork (leaf 141302345474209) (.fork (leaf 123709622460577) (leaf 141302345441441))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129207986053219) (.fork (leaf 133606032564323) (leaf 125909316690019)))) (.fork (.fork (leaf 125909316427875) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 4473317) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 132506789404841)))) (.fork (.fork (leaf 132506789388457) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4456937)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005287166179))) (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572060909600884) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204713140443))))) (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 140204310388959) (leaf 140204310388927)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 4522495)) (.fork (leaf 4588031) (.fork (leaf 141304358904033) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141303956250817) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12885426211)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 113261777895476))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 131955086458956) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 131955623329876))))) :=
  ⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))) (.fork (leaf 2695307) (.fork (leaf 3088395) (leaf 3088523))))) :=
  ⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891)))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 18858770448)) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 21543125008)))) (.fork (.fork (leaf 22885302288) (leaf 25301221392)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29461970960)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 31475236880) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 34293809168) (leaf 2302099)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2629779))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 41 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088531) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (.fork (leaf 3858579) (leaf 4071571))) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 20737884184))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22482714648) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28790947864) (.fork (leaf 28925165592) (leaf 29327818776))))) (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 30938431512) (.fork (leaf 32280608792) (leaf 33354350616)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2531363) (leaf 2629667)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 21 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 37 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))) (.fork (.fork (leaf 18859016238) (leaf 20738064430)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 25301467182)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 18322210870)))) (.fork (.fork (leaf 18859081782) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 33354596406)))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184))))) :=
  ⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483042368) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 30938759232)))) (.fork (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2629699))))) :=
  ⟨⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2793539) (leaf 2809923)))) (.fork (.fork (leaf 3088451) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3678403) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 18322391116)) (.fork (leaf 18859262028) (.fork (leaf 20335657036) (leaf 20738310220)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 25301712972) (.fork (leaf 26912325708) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 34294300748))))) :=
  ⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 25301729358)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 31609962574) (leaf 32281051214))))) :=
  ⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 42 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 30938923092))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632)))) (.fork (.fork (leaf 22886088816) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 27717927024))))) :=
  ⟨⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))) (.fork (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408))) (.fork (leaf 31610241136) (.fork (leaf 32281329776) (leaf 34294595696))))) :=
  ⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨(endpointC h 55 0 42 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4309255))))) (.fork (.fork (.fork (leaf 4374791) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 18143619719177) (leaf 44535120011273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 61028197326863)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 683387633859443150674689409028))) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4243733)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 688339998553290462583100424198)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 65426780774423))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 18143619768341) (.fork (leaf 18143619768329) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 51129237069845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 52231030431771)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 61027123585063) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4374831)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 98409982107699) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 100613300412471)) (.fork (leaf 65424633159703) (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)))) (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 70926620696633) (.fork (leaf 34638576115739) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4325695) (.fork (leaf 4358463) (leaf 35738356228129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))))) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 4211015) (leaf 57729796874311)) (.fork (leaf 57729796874309) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (leaf 44535523123217)) (.fork (leaf 831958574674898568059919368208) (.fork (leaf 4227409) (leaf 4342097)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4391251)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 68727329235029) (.fork (leaf 4227413) (leaf 4391253))))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 4391255))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 119305132515401) (.fork (leaf 52233044189211) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 52232909938767)))))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078)) (.fork (leaf 4325727) (.fork (leaf 4366867) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4276581) (leaf 65427989127267)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66527500755017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500509225)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 68726792478765)))) (.fork (.fork (leaf 68726792429613) (leaf 69826438324271)) (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 4334095))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 66528306159669)))) (.fork (.fork (leaf 68727329415221) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 70927023808631) (.fork (leaf 4211063) (leaf 4325751)))) (.fork (.fork (leaf 70926621139033) (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023808577) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4571525)))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (leaf 92918464454791)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110512261111941)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (leaf 4571535)) (.fork (leaf 79724056485905) (.fork (leaf 114909770817673) (leaf 88520417943569))))) (.fork (.fork (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4522391)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 120409073868827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 123708011454497) (leaf 141302345244833)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4506023))) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128104447402121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4555181) (.fork (leaf 131404458746023) (leaf 105015105871919))) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 131403384741935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4571567))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213631667) (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514)))) (.fork (.fork (leaf 101717107974323) (leaf 4555187)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4473269) (.fork (leaf 105015642841255) (leaf 105015642742839))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 106115691389111) (leaf 4407735)))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 105016045559963) (leaf 105015911211163)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866551)))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 106115691421881))))) (.fork (.fork (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 128107668906181)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 1134023805746833191920087416906) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4587979) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 132506252353681) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 119311441764563)) (.fork (leaf 121510599237717) (.fork (leaf 119311307415637) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 135804250415303) (leaf 1163737994057486516208356474966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 4522455)))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 4456921) (leaf 4473305))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4587997) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 123710025179297)))) (.fork (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033))) (.fork (leaf 141302345474209) (.fork (leaf 123709622460577) (leaf 141302345441441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129207986053219) (.fork (leaf 133606032564323) (leaf 125909316690019)))) (.fork (.fork (leaf 125909316427875) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 4473317) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 132506789404841)))) (.fork (.fork (leaf 132506789388457) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4456937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005287166179))) (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572060909600884) (leaf 1238016210762704572061983604852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204713140443))))) (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 140204310388959) (leaf 140204310388927)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4522495)) (.fork (leaf 4588031) (.fork (leaf 141304358904033) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141303956250817) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12885426211)))))) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 113261777895476)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 131955086458956) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))) (.fork (leaf 2695307) (.fork (leaf 3088395) (leaf 3088523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891)))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 18858770448)) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 21543125008)))) (.fork (.fork (leaf 22885302288) (leaf 25301221392)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29461970960)))))) (.fork (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 31475236880) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 34293809168) (leaf 2302099)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (.fork (leaf 3858579) (leaf 4071571))) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 20737884184))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22482714648) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28790947864) (.fork (leaf 28925165592) (leaf 29327818776))))) (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 30938431512) (.fork (leaf 32280608792) (leaf 33354350616)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2531363) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))) (.fork (.fork (leaf 18859016238) (leaf 20738064430)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 25301467182))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 18322210870)))) (.fork (.fork (leaf 18859081782) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726)))))) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 33354596406)))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184))))) (.fork (.fork (.fork (leaf 22483042368) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 30938759232)))) (.fork (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2629699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2793539) (leaf 2809923)))) (.fork (.fork (leaf 3088451) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3678403) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 18322391116)) (.fork (leaf 18859262028) (.fork (leaf 20335657036) (leaf 20738310220)))))) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 25301712972) (.fork (leaf 26912325708) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 34294300748))))) (.fork (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 25301729358)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 31609962574) (leaf 32281051214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 30938923092))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976)))))) (.fork (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632)))) (.fork (.fork (leaf 22886088816) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 27717927024))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))) (.fork (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408))) (.fork (leaf 31610241136) (.fork (leaf 32281329776) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,43893531317140859200334999466348546,329669314667782341886561420658827857923,249914984625692740376979467474434691080,249914984625695158228834904699001540629,297767842154853557047076814216054706314,186104251986542214890497141950568992918,186104251986539797038821883895200616599,43974660955555465882030788471492760,204715715923834479875035254791665914011,22717804197570936019325552790081693,2795589178279578608743152335584827031729545696354209435809,43567507215594198805125342282715299,252573765135816230549585931142220648612,42512821916204311943080085215842469,38944762048520955777485351886524586,180786690887057399296261342489443832008,65041907921175605201674990179909239969990794612951,180786690887057399296261375476134842585,4536095224758256227553485590746,32886730854116157514563312765433374896712696565982,4496476306026850073976747790559,329669314529127012267222960764056244449,2177945403340812686520137377560824216293612,281815159094122286975633414628268478792,51226667722444632895062582761315473397550343686143431983665489,36348613619248819020206102291976533,204715716399240931661029344854877540695,13738239170499473369203402596375472641592136024,43567269502090665129625028923593050,252573765581478272060221599536183152988,4753999269073820604872522731869,22717804196366732980586532435136863,3169205089899514502266808701280,281811994949073091083036218040371122529,281811264752620426047860531181550571874,34400878286054996355003299541553508,139864740197,140940972390,145237709159,110339658089,297766625527204496884829708158133866858,281815159004971260743622292214492959084,24989711405599679413259709092335982,42269670743487100654289191162679664,129667010930,139865002355,212692057483959033993285391561339703672,291121621541477460303176515835970392442,3347527697054309484932488565115,281811264772426257750606996552715342205,25963385923326578785330459764068735,285803329829589708031888176537700602241,281709381577642519368962434,3723878398533872701730916635013,30506011848043778176203174583112071,28337441763843861025161,8028965252845045479524341615520331845220307340,25963385999498202670148237195743629,212692057929625910616795628322530791823,212692057483891333409445156183183167888,2206991148294064896001969964121238533673771585601999573393,26612502342227583945252916340986296,329669314667782341886561352488838500793,419653482713781394196729956601185516816172968823792960660410110399,212692057483959033993285395959386706385,28162468498565506508878739902274861086786264765273372457877962463667294697,3437801330391542392523887149271368370268929717668961967441089003950589,51226667662580063703914265891936602471448303569971258880070143]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 114188605196877096414986622181138272754940495013419815201423618062389739659131008916737518998499222610972222108490636548941301451815310657272829617675958567474095208999460176896564091952345756358819364885252229805876363702766016841465746839652109735287742210490093700279826833817787907338637541336489560265427842756254245238044846922225079987964960628174667235738066466014179764625884881532286766462822764794211760980803717739823159303618319570686043945382367135631901756797088942860292357851542174656624989379010632320840866381993154659635977021071520380103298261990317581583694856126260770984081345084988661723975613660096411261720254168135347197757141620152702016060563543156240161394098437000656619947605503888825140650556493068335650301264602191033981314213539991046898289281467526345246648419761189114332814969842714080363118602701376787968714886676344837001663458186141537322908612112239487003768060635909427349473945490073521633769474542356866878187738972713035474074049048278262400415827186269148845967221066051103615343388023744098795668811327701912145958935481469174783398999647955235909631632257723762359251611996682407580731254505835873503048494226512157571035193025726653469045791400422734726397366458266390805724223775118166686825681181617370077708629409180039230189902159745034844204838061235433925448351945938624855456396607285957385844718991826098218030331420581741504414293965196849124380641447247077815269622712266525008897707969214769780841959299944339774307776628638389010536808491535601808661236824495945231820043687715977671318776312674731238733857919134991724693768752121833358336186373793028237957985185935934450436200142831996866763181659679782603769361742483178962503519300934161244287935939975748568993872273516446172331101098213495425282320394590067930664845909456758933626586863320813711838268330735749367887055695480932579430506027019842651423037502399831830769666161985279002186667860558776183585733116884018246691405950348249024490210125830568735818259226862323732726815691844369211679288518487967412411520633201141319944720340215790408132583559902922965935578489608201036749250368658937163801981191997304497919430464922627125424362675759996410556327570971801626225343449711758470117995356463059839094214533109836461091837074833884623168032585881845782647126295530682556603604942969651300088399065141675505006151072974181210529155543312779764265480331082604514815159813524976798875595986939488503736576800918884625032076231804553442109587784017328608865639603644322437970438464593866301962873122867093808562422715004258995656507800849511167556012667383358737557485784564569783009460182895810709491991366987391790121886865106546636172860454831583420196096948558865598690297144079715419103333687503030007441403836564128457647001044825121270888915064924150719231842618098545113152708014557631576817522756725930256812705024391784551419703926827182621685319547604889332675019986851521344904777139399848420897714936546788499951231467327235235968475746085139880274244082852105624173322559602775814640516163661236892167252763680009966391825701165726856112304257383181640095967625196092490603298572978943951822)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3169281252668872079474821173776,25962752021863400093065534578922003,25962752094399687139706233443357204,265862232723678548598829126245079847446,25962722379003041012121119165551129,34401264525765547754731697400451612,43162096766047774152942870219264542,186104251986539797038821883895201075743,30507200398628662128219472053146144,2341300877964058310528334680080217579885089,43242750948432238402841872903016995,144701559332,297767842768886324823232586211785708069,3149471794041146863022618120742,34400789148326948323602013210513959,4199373111202938668743448072744,365496943813717030486846177203223508024276319047591629207356760233121887687209,367306195208053385643285214889762263526857666964142247358151987553417005044266,3216471776935067264816705398683609603189674626091102823318281522841443600503837227,3216471776935067264816303664172544855620789135568017532667650972092997902295011884,370924697996726101379873527556732185612956659480209122922562967654126715310637,349213681264689820017205836333933091485111058536256268094607119636264088146479,297767842154862020708585894520412967474,25962722349988821341376621411570229,2700651025758472944734267859712008238142009,32454242362093741088905258800255548,2341300877963929563555027474510490168103485,25962752089563983969351706162401856,1039008714361270012598255159102313669984494025191975712043323817496346194554864385705855324738,40242836246231324739646833957540419,285803329829589708179498160130666992196,37321971159045143031472553543995974,36348465030176330186136438178845256,126831086290850802873367683210563818752150135109779207597647808957517796847478774806516298,2504627776457083889428273678758212391047758,34888101785837554388561591848637007,34887794776707811614253449079099985,25962752089563983807211123655053907,421300393734314948312838144015719170304744832167305525934000706138,1393956766192570116406905701574134958133853,1481023850744702943302068360190755915174494,7405832655303098032860190200639126858159774909499028279903,281815158995077412869076037362729095776,41657524977320113908159717963498964063937754141284,3961659608259324773984574607975,42594189297145527381072347183256169,34401314102605517420796239815283308,35374632025900666463176820036080238,44616326149135379526449862042310363587648497414669526064539557603514421873,38944762012252738377101318684676722,329669314529129430118844100839923421812,1484751216796856746488319447382238405419644354066551418,44542568424457712653901311507501692,38944613459447729001544549563110017,160191122265759653997735013575931204229,329669314667782341886975683652945973895,212692057454248473050364196373801210505,127620898083944847390648480722466902676,51428270719527079497341581212689990483756110330644094094414502,41945152189828673927506035142103721,160190229542621812932054165234733814444,291384330431801868715561649,308311653630080067805385394,8163031092799391482312879225599747512035185337,996467079758656230223302957909122080314043,38133366589275718217158620500136637,10544766670265815057580245487241964792448763014180277588671,204715715923870748239973569215937516225,160191122265731845604704620197658235586,16714210981492461002214066117612228,9318476884964324851664389384741522083027830441895981945544,30830976061325863755319075577107147,3268289863133308068728265839308,40242826342711010456606833787802318,30506011848044368562085525836174031,4199313873395037688543783949010,200727545010060170946699873308924908243,200727545010068633427437175704557556437,209169109764028522096759510,496667669902834662626909512555934099142009554633907923863603886771340964172504,305741993383089884747231710163694392026,170155869668251019964563625116552663781,737246709868750562452020250820216974100185243356877592690220798700,11280364530980378038400388012060403033425221266563219854081,30830530399284353119650679734309647,1393946127743897531169916802525623562801937,38944762048520955687408959950426922,305741587804222453912633502745214980935,15482310321955360673384064274523969209406518663056139275658976663981999972349103215434,119868560906988758821749461172566387290626891706888618297837764116747203684452158327427934,200727545010068635050768679594824766357,38944613459448024221507322953864088,2911758290802529200292499755938,187428449716935442372303115347059610532,318948320472899267054856240659722031697589731211216339345305491222913540842118836998508401548535410481085386173518810,12163225639456806513634387117324922621347724758801905521631,17485909974969102967093523632053717640496728089794069911030822687428514409897333101565,28272990826262594735100131215690306897966298218534987174932876234238202879]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4909204155224483899340791593501854198674127621186790882612131680906558347446205678619629734129626376257949410594011899110194177424092091929531544567333796514851216277197268047142779789813327504114542561123760359274671936088943789490394513034108070126058881220013424372040974765207220616361304396673404648924612078762129556843821641713475088259154248166748062584168000217792264419437589320352519789754045724844800974740662957499231744649460906487933814844770139544478516671942992964642489738081872913001125129998312647184972143383712136268881629392636704316171221587403497141058756251749477681844920298876155803663917315650257069659081283502573452236272574075469895678183235682386086911946903392050635040912511654684724505826891887310564236527756302120191126638458815293449720938401043421140151439146056283813929463203188124675396445547973326305962319658016244240151885349151625658323888444305130569635667083156867354477640133619450752868584768845201646910758217657985336299796415604312841526418638371724718270603280867395954008420497278807456847778775498751634842425041739439126165618990548505591114952172456815808230244996127285506219016150469382644198281158896433835036674777019209166860749827344119955571725221397134263950588484191549376538113643726219827067874260016886257908795971994867722070786009995332043274931889127242699871522582896396441600195679087200270337624942349070257020658166316093273517482237834491293790442535637296882888973989226768786205840671848489906985130419575777626242660462663260274530649799634359297366007648271103954696092421509248093509207674494649137561588912233487609139405318170175444227842361254116899738422235767882603997048301805337081696316656303763286762473497849386796528919691083562245109799798044846210354954012589173660087333220896560667036225642990696528308635652901939022558530743316253721216927057457322948999012675451634854185009401351255413166405470371985245220500534934954899796998536284299480449336628727184774249737649579139291117354675244831068005518581005923488321557981096101342765649140459370245018351506394898125965569489730728806813141780703445609147054308510442059785248784767601698679638133490555589677870646831078500430928704830468290068411939190053275159721603996114507374382250254395225123977850970900839671627345937540371211493067752635416893467313225849840422811281951114473720454299253638385336121716108486614373601635776144843706052523967661842200311310260551542462319547654289452001226054092643327159609401864993889381217862368128646139436002430643918531325395575612754768890081711838127511345082404727967137720061691234273743346892496795949171873306266442349050808518030823923666135447288249138181608163181190879147728534595930676691252227538299531083990933381896179484329156203780663784773383503296540386931922106565819613225503961042704507058385854360852816635658529888553678153853371723506508807599017118428270044462230406919293635563993466494057674605530269537142185409868816480911804820356114899718136068291063580116993529731738665835935969728065397267502217449656614130048104975893004906480586371695999408690377755066941778191708878249460704309180076773359485637054626798597355065096037469070)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [69726661152456747489913770094912325074981968251022129925846811107758387724220305574500904589662622778,3941850149484205748954369037524,291121621541477460303176515840265360629,4476666848432088471460024292598,3704068939758483449699226031362,88066090029046206852460419461132676961227022013700,421294367250770331579770014757835873571215388253497201782451606797,70820753810901224582919190515126814448035968807290445740858176742806320005557810715993476129782043926,24502874109260193320881697697502489,766340951912416036635182797898685762108975930394842395,19982861663950575724766168316835268115852694813,421300393734365838165225507950180144393438852243551833016329049396,11630833820200877878567070608506798825677031169205089185442138942076311192885977042311705234646620219963635000740182116499008598760232273,394394582597117796935245972213116560705088535246395575798394846580052650588649160759367054758615933113803308670622411361160782406750840382437227478191085163332451702099,573444380658658111438658348226462298589328869356441040998773394235462595617234741586405659615889528722839,24502874146735860711267074377717148,580163615218902831783274008699918864066150443137925890687778244225147896180078163075581080573368204858792,6277865060527065260115665083297446362814382005755988153771,3320374377260618205589801177089002894325498993309835668260287436101393381121791411,318948320472903746544340575907232524729075951616187076480190171273761914789096909317895703291134412998792818121577934,347268662806679534175832074657906484156232852997964908837641495777427111847244820728840821313106707111074570657371647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 924499837533132682255143484961282614251886893852011497521596129637654418365137557525853317771000096891195112877532168349413191934386611921091974801224070941646668278093692781842808086303719821770214071556627372843708040176527753983205075138173999860448626258320399081965861701103492500578138587682747344682778181159225949610494039086806856454044158863920384471779678871518131905939254570786456102712388915695617571487586880285645245074518052680901568512313973021300788972089888999886192546912042553747977543795829411271827041575137705270452276342707800279022535860231144947360335073276984150008876958671315003783631168477700878184572943958486971797097604426092315253436135808903146448747896115041256925996117837492536404961297704768895752896528108305630657940340323246308130701573253844541915735938302388853470140319736034649389571681895264428930235355489447736866279543544871751447695199490789930491081433462903643163580820084080096459723825462375748718821756056114379008305071154771998785758033563296994311900403897112799870288639202647767435981677545474771625191222798478890193759646496765830672756028196732211003460520727664523046962500159191757813872938682640433056442032231981614545297996266331838172136061153086647641799614584856976388923768020403239733968906154948748726241794608638609614204663128692110101851493691227326418619348722952185811166554198960730964411108988445479626165367326081282234706108877661708316964903580828581265627248870302153920131624319672305628435605557003289492152396240169268271516369678000793538155815276942776119105734478948297740871930738264250002092335216672477485586144172966724449701719133835035369467208786464139038735395358633132663718103878789786235455895331130783479191600187532916924453957459799113032597883151199968606560856357536305733971380866534458559580844783649972165506729317626479845185763680724208330120556791293248589104267919873505914581650409825191669957757584111592169194610803883451418639132128345318067625827592798844091640543269653014338027991969297471923613587606194025413896636688213666919733474655671268492891273134194798189697143999130525647620818476173853588433809389826531975985789278455968787736140411879496267944507301029080992727397109087031540742018130019381441405900432737334721554840645994256353410645035483957297680722603383343908538129987890330427908950739599716657853528362529033664461655853919143764071995564423002034996696255060036119996246801048645578047669322844964157724010938395815857126232928935017210759257151779348657620276917220374536754632172831470908826233405352763430240917691080417986229657730329276878269899994099924221011943982457850863098010666058402431484230636695330720152754662795906157987947951950104349778295034728524842339884351417042772036715280267442256057390275435991203770803562711026308769708000243677858643960718799144276)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [297767842768886324675532517439380133481,200734117808355358642840545602935658091,3723869935167475475813290907245,11419370043260310985160700407975374540652680886,1393966069733855282406234514906264747382464,329669314667782341886543331485206189765,486716787234042296803444512565420093466226644145849686962020551662039844951750,128822200733159160486901219910808894270597622764006097600664590075206327803743251957618375,11419370053893566677498561112563093295499843272,171476334573531860769539999293702772427,126831268467950589822649477230774663051809269640886092813355941033862004053795904377231055,115932799932142482258364324186231351897827748424709977245380489129573603827312569792568286247099045587,265862475865002157194043504385235359447,249914984625692740376979467476850611928,1404738121078634315356513872880699334301401,180786690877146625427060612515202602714,127330230949821052319883368703700567766147923242475511215501368358170339905117504276010742,25962752089563983933327306921514744,1039000258166148931698471293267747267174485560855624675955522906274445230030899129290804631292,38332820835930419957095088240655475245438979215869292987717251440349637486449735273756639800943876282513224734513,291384330431801868715562802,38332637344844330884869338377509720187089344936772873298888416357969722561529077128302507991572772907699422107583,4679299418448537592402919488031911809399786299975326808301732404820938711232470986270749114288097667523385340,447629066874404603353719703413782647213681477371455469681184446461,573444380658670339126104235670775003333551594991247584911931075080133161855857035785697474956893574404095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3455237731352706371964368639882118574931715784637309191990164562998539345544709391115973342883206956154614656345660142197721394169074559436585368016727150048720121186003603109630489514257432436948681033872060075543957925834976278849965670842725231576733399127107103872365456637041502214577511572374806368891407611871828128501866307159408144128523942456361972823139160666554165033924682054994271724322981430384767409119412015255640871040943795669932668038773056268517342392581575138119432079546828317920362737370337971491516146603974567660733898430771157625382942123539541530714177550639070788400846339266689583929188327837430150989698766158917440274994073599174277102686405306439837149501833948894371675571117474902908392732619699236040950836215198238725607594749325363952177908519912069703140722711120104968049570177934638994366356260480565890547258554194954344941986230282728893000775497917774923409910961253720157535693372206091857917741906378209030971290650929800362487095721666060215397943778411981451047197826126425119085740371370994535380673821814641904761268348322024374092571795697334801896407086054745210281776279281654139811455738838798994153381293672263928569327847353399242873720013064462166203792048869856371971367556377657176488654997962614033764084607302276628703246807762830814700926389177618960723826710353913912409485565951013592309420230455624094089800887157541118059085917399025971487716526552552410196586079722491898075931198974771958759605342852131896909436255511004853411965566402090570493160563306359806038155440369980894808102486656659077701488956948058638743002686196889726447137359105993693042862184278863854673674439395790895266488522621700095845849911538755685924777494665570498212942123067954182057149372705170626006195387993279220576298602208660635331448264734919122357272148742834587982138422346819152235897202993140302123188690883197268008016492757580148921908868048004357516495896812351263756672036682026268105032568130153491006855074263819243904798260127760347772131195872508403129991560496984541783154420652028393469931569378949239968478219527857274051969400963675294204088263725147703049246926409165367316233926036930747551918675299121715886469030166561924437606542674390402524329926203220989895549523545536432836434791200715441256688262095243228401836371319892361376504364486437092183977114930108564057354585746055499082554680320386221107043170461600058200157001537681683501218090993815040917896492837395930856161314894176016438556835025633548224891399505088343643914216489052692912261706099951603379027471561533453388765568982439645773523895076003627499666879357456335041520248829087771430064390051327393126041226216851231085179878268258502564486374696492920782638449419309266918638685263845815406412925237707930861873002205529703471570480048162674355867739331198145918023050645310726367978795585271189829159865269273496770973000987234347409386677139443569772)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30506011845625926320801136804272147,493049167114208026240671050808082713426952346432251905307928388287472594229282,4199373112531194322840518400131,42837340469862738669863241236420744,43486615319706200879726026239842442,495763044205707624570910995769223836267263361697852856027603175412658058205326,499381546994373755677897589050745333387678048718654123653836224912905343506575,45110475893359959425771834543511700,45434994447018386152554990564087957,138791065750,138791327895,138792376472,138791196825,138790279323,138790803612,138791590045,138791852190,138791983263,138792114336,138793425057,41944676733798531495709248820713634,139867363491,139863955621,139865528486,42269195287456958222492404841289895,145238497448,145237448873,145239021738,145240332459,145236662445,145237973166,145238628527,145238759600,489430664325502400412936325992891104901180180592305388611137787770846393571505,489430664325541895133684457526561216306537659411450637681695338787225308928178,146312173749,146312370358,146312435895,44218049870799285927118155486927032,140937828537,140939401402,42593713841115384949275560861866172,142011308222,142013143231,42918232394773811676058716882442432,143085312193,143087147202,143086885059,143085050052,143086753990,143086950599,143087081672,143087540425,43242988661935772078342186262141130,144159774923,144159054028,144158791885,144159316176,144160364753,147385391314,147384998099,147386570964,147385915605,147387488470,147384342745,148458674395,148457953500,148461099229,148458739934,148459919583,148457887969,500286172691500793733896105837455596262424241654709191489836936271588249475298,44867086978116139380684467528079587,149531695333,149534316774,149533726951,503904675480206419561630830652647204788196407494655708186627536788214450133224,150607010025,150605437162,150606223595,150606420204,150605371630,507523178268833055947869292400498590503253615696311726742303035272082820077807,507523178268872550668617423934168701908611094515456975812860586288461735434480,42269848960903835281478738002483441,43243404621879115461828206064212210,43567923175537542188611362084788467,42188739131948003989034980151105780,41945350216704183943947613135673589,42918905877679464124297081197402358,43567942984996317577863393238554871,42269611266746657269405941041076472,42595318310551499359806877611464953,44217594224227918884573400583510266,44542112777886345611356556604086523,44866631331544772338139712624662780,45515668438861625791706024665815293,43893095480028267547037878207060222,44542132587345121000604190248212735,44461220852975272587126889360791808,159525209876696388606557190382930499841,43812342201985809133755960339601666,45110416416619516040888584421906691,44217990394058842542234905365321989,44542588233916488025066368329193734,34401264526974030852492955592595719,25963197756440607443559670334101768,44616326149135379698101339990627869631869667852489212549726167020644768009,44837182032233079302158839708222932559430867549333770429461912543141730570,3216471776935094288938853827450315764882365846446507846196255196165537452044753163,3216471776935094288938853778410458457173922378979402977386361320365885542169483532,37159692081219635016118158491752717,37322020676646271670718814619048206,32291636424574613711617968346077455,3169281252668908119266956417296,3169281252668872081673844431121,2733434475017242671953838479634,4437086614293784211702045219091,4437010451524426632295009491220,4437086614293820249297304688917,3723878398533908730527935633686,3723878398533872701730916669719,3723878398533908756916214700312,4952064843050818288247934425369,3723869935610413541557664487706,3763492480381300689683561191707,3466384448821147227396076673308,216680227991626147812073671582868936989,4753961791930654664802058639646,4753999269073784576075503769887,3941811461496542637806823086368,3941850147122770305940413684001,3307908780684068547398021355810,3307908778618033211142551574819,3307908780684086572792720857380,4674761433972263605541853206821,2753282622960706511864854681894,2852329916837526664636671727911,2733473164185317259833700915496,3723878398533908756920509667625,3248480404358026903089242708266,3248480404358026903088705837355,2753243933792595895187973282092,3327718239459457803828832246061,3446541139975180761164048898350,5051104882929962842485103204655,4575694797429831507103957063984,4575714142308998702820923480369,215350837716757361802056450171237144882,4753999269073820613670764812595,4753999269073820613670763239732,4575714142308998702820921645365,4575714142308998702819847903542,4753999269073820613668615756087,4199315081582879438439014734136,4199373110022220940639400630585,4199373111202938668743985862970,4833217762395335503453115128123,4952064843050818288243638409533,4714380351523042100809141459262,4437086614293820240499064183103,4437086614293820249297305213248,4437086614293820249295157205313,3169281252668908119269104425282,3307908780684086572791647115587,3149471793893482829642153793860,3248480404358026903089244674373,3248461060364195340917863094598,3248480403177309174984658393415,3248480404357900795702069696840,4496476307207441694694159096137,34400878289681773813847194585012554,36348613544294680262278551577205067,34400789156790314666822143133882700,329669314667782337311174340452933966157,305740695368295163999969028906449017166,25962722379003041012127721604520271,4199373111055364716153771661648,34401264525766285732600836907080017,4753981135186490356633856153938,4753981135186526394226968140115,329669314667782341886975677055876208980,30506011848043778176238358955202901,36348613619248818930118715507743063,980096303299369373084565040304934219290968,126831086201922477013973546541473055075010444440362092175809792358878686642817789044660569,1287202962678927056298359362745851655836206944544627034,265862475865004575045682733644121643356,30506011848043777960030395153750366,26611551472501989515868194491079008,35374939035030261663501614721931618,2896563935180329289225474785376220488997219,30506011845625926320801142173079910,285803330275256584802972368094839118183,10544766670267242386942714080437423178983288814222006819176,489430664325513923163148041284296314391893924361680756383503309933338296752491,4009416002154515667474587137873727606529190461142453236773532334021131381939542380,2204283806928513914305713685426322688230851346263837526715276436444808422538100148150176487791,37484418632984506334753979539855728,305740289611161948329642283204863236466,495763044556198447164398126981275821313093479055441293765803617750667637463412,30830530399283615249872336041449846,305740289611161949215212099532488087928,372203474579307724337596985681841822074,38944762012251852933385782236813692,36348613544293942248382821322201474,38944762012252295673273344550508932,19983776343617473274592404213491803012799568264,26611719851690145441419647567272329,30506011840787713996916018015607178,1341079759840499971006083916684386130050996685400185227,36348613544294680244246560344676748,19983809010724697684683687476414479662195317135,36348613544294975356125141701794193,157122042436485520159703673733862617460938336803218,25962752094399687247816819930995091,297767842768886324380384625457659943316,25962752094407951443202838046874005,2700651025758472939899007879572004011415958,38944762048520955687397962955102615,36348613619248818930129712503495066,1677031144686099795064038543006562897467804,25962752094399687139712835882326429,41378651200962255605644569186605471,41378651200962255317304222540077473,507523178268833055947869292400498590541367899653096596554980207397506446170531,265862475865002155865607695309296114085,204715715923870747649659740058528389542,32453885830526723783090145503746472,34238985495089327422093531833014697,37159860451945310204367207345002923,126831268482783738704264858611392100671869519256511076856007215542066135740475908705130925,500286172691500793733896105837455596300538525611494061302514108397011875568047,499381546994378696008366178833114439310321709334216366206491299542941792901553,265862476172013705378482625205320030645,27748455804794756830026510030838200,751327671079381300143742187551609514912241527158020538,1727533339442945752417509618191421242680676713824460184838419691775444118053832117058016647613,36348613619248819002193903611189695,1481023850745019875295676635358312045746624,36348613619248819020208301852236225,36348613619248819020188510105639362,196210475538831934647383962920441103879534943508936,269408099156990343750078204944663368059641247310125513,5268825141150053860269454465482,41378651200962255605622576806566347,41378651200962255191273814338542028,168821191800840131848027118312841203506587338119631,44616326149135379526449863869187410251277145169275566959893332173430102480,38944762048520955777467757552998866,3724022261739514582722989005267,212690516020829156466243086382749718996,3724022260706406842602706704853,36348613544294680244259755021212118,212690516020836418285482280756957944279,36348613544294532688325962169227737,2439425823195878592472441344927449115695581,329669314529129426429441249515931179487,13471038612160898995457470462353581359141132768,180786690877146625427060645501893614051,40242836246231619401088478442166758,3248480403915305045320213469672,329669314529122175530854708355058375146,348928272010818129802198241841128774124,15482503024420168657217640782296684579479707493038783584420059877722605326156490185206,329669314667782341886561350289278376439,38944762012251852897356984680978936,341258444614200919313745958197302217302307576102361594,38944762012252443247225932884711931,3248480404358008888690196355581,5476929649892202222477537253886,156864157617870762744337563727712852479]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9042326518531857564567757772863707159327107401069879526153855049179381983398005658879649826318010625661412345928069893870238405547013437635387732661756816548151697054430774914194087680298422244985117515142594280690829754240545852418690901776614959051487432476351272302237324109442285398470880712684034346780914062423348688110561886885477060925636669665811222059511571855157622299436190719041135351135802502244858756603437032804993345280057844076747429437833510319025079526807970856710925062191934496031971633839990628165584658217992142517654887657327776685068889952452262020458053173721223139247029431343570214173744207041512053735324770187013922344178507317211882861305466744566671475717570683022903008288283542594784942869531137870201929914298595544286476153788990728272724001877027439611408187991236646877120530432130086258231080854824035843173424671978313606166392597348175454855797144924082407487017056571990931135139786572451538168403697019507627399725067336306267424053225442996417440205272958821280634022603082293545901740708639814685134410206830484411236696551264397836113368110562162851690704563013678509221256474722988574895616570341074489404062299117585601014850875974497438444232335516415670134360855670877143439842530972391860317429597133320700515929713644289602545615287797530973773347277041484325395042994458584656220820777035228705037596788146014240454734968783762405730166267255613163358430552455947376788525384849726031815300621408677652429466408233134384998670001631581807869539770172323799894299300889293249173775153391247522188466691961248220007980726328476969423429890013949482216842314471890490500784749332601289631950637058405760446909672322563021548555322475410536179434789945973211632706882827018401694259521916948718299501274585336514177160492335311651435396669188106821535717136769602380060912761591180483067269572937219260382094987003730537184597998528470136916468831207503905988034323399248224532130611587552114941105487156328060984998000582438589136432258054368217956619118377825218213208389819561689174368828822625069098642608902038775922551127047146603646995818937602167613254813350986370474491283288295552653311373594994366261582274281018535967044210734635297373892710921571139311513397206970366062988642447544018696242141287578642965216344667567073857302769910363973661261144136110104188946357369945882261188350243795468048223803923554780311818475880660601132852532590661818286271573296230420653566709089718727263531821126199794872259035849076137189327655333015052358463563473171065159945344372482387687602308030755406149212065927369241622178099524942017947504690331123043962490069918824171437156909078883360773712908626885588973205713598297074141254570069435930338099448589136811525166180148272932752008600368489900364930140165893059231182708227598795533691112678000889723313725272505001400436822307436914212479822460474827946203754509211601422169412179187577562248312907312423982969562349311275392977446103995721345069434611866198300691119891082447074944519935201057235485883954634279225393124741697096614341006659080852648672386650655812156565039451074695448488284812667421704920052519926913696929942031523011260422903806128417977353610994747835692077173735614749874314884092728539785098796468723451519116799000750368985467323466469542505828238267821456498788885006107865993134797379809613905881270626751164347131235594808455274613816667511252476754209612374071532937084499641676687872247987647431538792163589987925096966471085321041458319082664745065587966099454373553479245980229099864402820207780388615633447230682909523810041567226389208339570764930608803922417065903262796222129677047012226080883049125400419539136371700144702203968078285874733028528490706363743775503643371273965333818861459793307812751285234686849343490575451325177390095320435343877238114709544333808852101739581383798212586971410889910555787361165310202296967942103493005201447964417685116808989826006027206563060762796049736441189325907553120120827061263536215519586811046541594882751099390500343464927751141580879842881561486307107522547652950955458721699209093668876191060)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [44866938387828230500183356050053633,397739251164516792961964548,311059148814575586827084950650304993798,26611551472501694385977413647637000,22149421359698622022599799208155657,8438462950027488275032746026441227,489446787209418713818480327889897414382590844353076009784073875619751149345292,138253991962742876746046859520825104910,19148843016445345784024781799430673,8511490120864970974321450767773276331461525341236995048980860523661651681151834943289710370789907,41378651200962255605637963526412820,34888101768912445249870633092192789,26449272401930184010181749831211542,289791500535351403996074101564446775832,3971604240612295381216374364698,285803329829580036330057194135986018846,36347989618887069809970807240137248,2236876382549865697117186400440975092005156555798527223275774679757485789318553665108987779620,289786957275600186021736869247859726886,37484418636611283793597867063974440,204715715923878005484186006542571313705,212686865177196978851373818865549482540,200727545634048443732645679314963470894,41378651200962255659665772335012400,627198254804636720204980296591856193717975498480671547256552107704447779246728521736502365348533876398645,30506011845625926572996116450417207,329669314667782341886561420658827860536,30506011845625926320801133582129722,904032306555553959089378854991524403604803207920097855,904032306555553959085484315401121974477038676600953411,76562286963456630884397008861310570522213805966878850983465822570979856552837773480201317580191930949,44045678570476938492506955148996933025872694013045736661336945201189289275029824056876821794452402070393527284676603433556554,354244615769565360657607717522465987148,44045678570476938492506955148996933025872694013045736661336945201189289275029824056876821794452402070393527284691997133216334,122151213647,627198254804636720204980296591856193717975498480671547256552152305938176307974804807938946674053907323472,36348613544293647100473243922864722,25453479448251196646984339024553187944079885006530735270659690510409155347669647980773801852634571319658072812180598945847892,3723877189608053087101741963862,41965017434389698994899431035885241410077246356048445281603365106438445659,1287202962679106736687261877917840783126101621098420828,627198254804636720204980296591856193717975498480671547256552107704447779246827572656418846624443025955422,11240925983341441521007394059237973753093757536,1377018814961397298710094143134070100016189727008234082,27098388727737259745465289083918948,353584951580955029456525739244800514662,4437085412451604391172205091432,329669314667782341886993695853505944170,206045106139284562441307294615890336364,252563705030939839788697532302248221293,25962752089563983933305310782462574,186104251956814728986137381747525163631,12163153803728328577565910284213938512085850501979114478194,30505942512518736502702754286443124,329669314667782341887047811617607129717,269408099157033899893044085076450046244453651451058807,627198254804636720204980296591856193717975498480671547256552152305938176226845166393332228949467883215482,35536663516926800193909147859360379,42090562382721712225642074846662540811777272082871593493509531502026156295713619605328006170406718497027950484096,627198254804636720204980296591856193717975498480671547256552152305938176307974798762571942809165048683139,329669314667782337606862684192157211268,4437086614293820233901189405317,354245183993957794326849152608494525063,180789044280397931634582743388680100489,627198254804636720204980296591856193717975498480671547256552107704447779165678127201183598844255634823820,249905248999747460172139049569671027341,41378651200962255605622568215616142,329669314529122172874523561740882942607,43484089617517742749910672974078077134029203806867,2504641069548526305335372002714241869421207,348267877318712142683245419468543040153,4061290858133156872007050732513409924089023920245304577737548855448556001471928987,11280538133259982205459231384879482356524236259778277808796,3307908780684068547398826662558,30505942510100884899502292956060321,1039013190027549266857549076241240220965851974794850420333034663029870883946129691098500995748,36030374948895174542135287520997615758824123814829765210674714097546945950899377854144179476050350417247518216403340492905127,627198254804636720204980296591856193717975498480671547256552107704447779246827572655680850760705077516970,265862476172014913714006429475520649900,354245183993957793293813470082250152622,41468604950067456088755,455767690506018993347861174,2703702151933648721566110948023,40242836246227044608562604036070072,403912654075426133638085803101318704042879104794353699939963639557589017578841762338937185578679616984354975960373946,46935312921653393348428359476167930711349469750603481017984130990627789500,627198254804636720204980296591856193717975498480671547256552152354940832365866717848075713854744559721150,246647727840759599518325439,3723874771756449886640411515585,204715715923878001794891252588375317186,204715715834672573900997489475398572739,28315135193648142646317009315633860,9220415131473279904743260844288931987710562971142018702022,14901746715724326404119465628872463126048439524810881200665223478735463947309908278990474653613005366986646877205739889438927225142483663,40242836246231324307233082828954320,329669314529127012267511177946068425425,3723877190198438969444136557266,30506011845625926320768148233296595,181246185890695916327689641719604732126376664406752,36348603698803543262561294213356329,22124778550444591446594293426587290517248580396,1039013189845401805320328426053715369637211927487256835028676981888427333738999187541592218413,36348613544294975410161736666749743,36348613544294089768259201663408944,26286993318060046896767398479764273,15482310327383114869869817693050910043336235893598888205054906293808433428078343396171,208514903640073802932095705289139715637902417973499783337244184661271800608109759547011565799973736779460293798525859335883561827,573444380992426457156742616646727129153015192736471723591718426453052930226999100680907353687082125073331,804545408168610345332038129134622451285067508500952685061945784799734364445712606372980700506230537855373142517476196930932080477311487136634074331621727231]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 690491331085432870954389426918013209122755296562880296650173433868221811939253521037535648716052819731020577442733286247242346854448130821765320017990564186702409377611524644441032479590616016906928867303725905210479888661686291475494357615239067895232051671567231983350960656152165691742937795029089246630601770995799991664905528931371353254519236593266046307018268990706182020472033197604551952700279218833498897837191424216978157195922910142945392672954512142135836259721058667236699498651419884446865037325130953937984631369959193420629784986061731440916612506312677188937182918239299240040584638164900754511609642523548539749722584559971622643613413610159402705140935246688812397625705483430667251298185202022512576164149996411830058643963941590346790573354142040046939824702862449596516658435203395769013344065414368678787732965837025083720002371890028598797657868192577389745766417469029840060349569367780971278468697346634711071855744533244501215734169009553330461708705693851488475673734553910468648101677745869013021110196665990877932018874188937423015534077207709567466763381043823139050206089289758315605718503776874081186798125464884520554696274900066175913793346696638941883037960569799364003971403998070312912459944202539341600942429217632470636169602151870616136771352139437841673983686935056563157282040037078930098764050559435622185356562518296257002683171109617598571305789108100446029382029386536125058259843144740846269640524498426537864790576973484714183279699095763740124488702905644740718606511465116532785806991073385748826689433916857829496331651779694807109977447989408523418839929906961180823574409653112939678465998064794780509106532921582095386440243999821198398589501064300867338542338186145362549697057198233402886047531798295432037803117320302349399800313923073141341772453940723299610010192816919596015952819186524071653204865078064853755129110379233979788519166045653091250933568395220304490866115161735869878725819638882103182458316394098361687013322774838510203667290402790977547671274307542089698197887869393785875053672333844257556103326391783773001047533120951600386537634841377545460374117018729805299776178877497061527072334719780211930111623736700468615978856110934863442823130404601657291717760758780395566513301997612135684558051736716033952786261690220090596381245178912393072141629435356628178628138359205333969544699544608679665587733284415588124161276690289369342863146781632947688593924552789097618315324638563236641555467088077834903541606462411755947472348043760009565501215039347656630138682346551219753506919880973160579320865784789930977674026790719432511621922125978216071451478997857598731397284068028355523192679776117543960866311368405401991671181691340410804871167117968633396909293596415540293554503881283436127949797467172538339894999873546401149545463398638021367520572347204906342562013417884046923747386719034329170182148980393092067863226384413396679996880705484723150835671608370797190942215336960292074421980234748492809924139753513047229213653365580541862202452451160811861592430513217975716937925451421342244466219880678237194426737287687272796079728894696751907993005354060034824300569231502944690709300358181441985328092560043726952078450)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1039000258894790587557581939704751279497668906640968582393982801258555259546364510357738134548,180786690877146625427060645504041393196,1644360053834124842595500277642556334316604,7405832655303098032860191580090577586179988845245466156094,2700651024622628290324645054591385770302529,38944762031595994230822947792100418,904040344814216246511890287541567807235314452946590787,281815158925738261787795402014312209476,147921341859509855069545695861062099988862982356960545655599920642734516436036111413803071512778284102,40242836246230291289558373325347914,3169272790188170816862733474892,329669314529127012267511116365095771218,2896650335486922270927977336381814061734995,38944762048523317050800976669187157,5051103672675887553964964519000,329669233399483760924209034749625670749,4282249478101933452294198662470003727112936542,25962722349988821341376621411343455,265862475835275876673440246468148993121,495763044583201187395234518456530754735627783858604995522476692974714177887331,22554891260597162133749832310004837,3723874771756197643273661881448,38944752128075679929761952311549036,4753998060147964961446329064558,186358230314045487888251528052203195662659768556660,5620277838513471104152997434859958932336876661,35537218121317955232211248051068026,4753999269073820598275452968173,15482503024420169075103398953576086318636366079553023608393024419361856553339903384842,351586728002387962581041538487933836556,204715715884220399208234942742804602125,30505942510100884917547477791120656,343615741572949244039632369337932782866,2814868249599003307948738246077946802576661,10397712944839732758694814219043663098028578043409517878551,186104251986504738041974677508349730072,627198254804636720204980296591856193717975498480671547256552018501466985043185561058310508250809610902810,493049167114208027647183210227109123034793070124234754461498480040058409098524,1030352308396678145750697526672746093356981925618412642603001299218812127848233841141160622061888198516002,4536115777825355249546074103075,27422946905149826026989546490666277,37159692092101738334143883918810406,484814970777868088527396135,19148456740462739592814643741039912,32291319492581300620417374741437737,32291636405231357677767748917239082,23853123972658047144816119916895531,203386325559850936588295129537867521324,36835133924361464071286379633548589,36835133924360283479665662222245166,36672854840491326993900825301065007,4199325962653197797241613720881,4199373111055454801342875606322,4437086614293694133112160034099,25963197755239945819331059543711028,4437010451524300507314308259126,3169277634155644652601455582519,4437086614293658086721343987000,5159836853209985630387390553402,627198254804636720204980296591856193717975498480671547256552152305938176307974804807938910645256888360251,627198254804636720204980296591856193717975498480671547256552152305938176307974798762571942809162632764732,627198254804636720204980296591856193717975498480671547256551617071708558630295415549412557529480666651965,627198254804636720204980296591856193717975498480671547256552152305938176064585889564118901586686891892030,627198254804636720204980296591856193717975498480671547256552107753450435304640251490592752934320347389247,3723874771756197649870732565824,36348613619248818930112118437977409,3723877189607836879129082043714,32453915507237153225034192329907523,5199488416333533050810229988676,5239046876671308893378708741445,5437272044353652465894066199878,5437327665273008792122359422279,5427395123654208079483262868808,5397655544949697129464526445897,5556111869978225804651614346570,5318275039185573230972252691787,5149915193842761513585971797324,36348613544293942230364024766209357,5120204632899912386988392815950,5358043881839388128300522249551,5437269626206829298261298421072,5476883707463961467058070396241,5318272621038750063339484912978,36348613619248818894087720539561300,3723877190198438934259764469078,4437085410090421160731156127063,40242826342711010330503845198175576,265862475855098636879760462186579238233,2439425823195492343089745482477069460217178,19473292221276414624823875779173723,15482332578464811853543015038876752724688629270757407393843461345230012718763990228316,627198254804636720204980296591856193717975498480671547256552018501466985124315199472917189946598616046941,22124778550444591377269651226605962137548791134,265862476172011286936547585587996532063,204715715923878000761675388690687991136,180786690877146625427060645501893746017,1377018814961397311337922372282001047773227418799971682,5308116408388396331776202835703656451886128483,1484759985806680734566151157740958848232116860325633380,1377018815095212671564847581162046185396555404418620773,163706025371154781616953599482190788302644208737638,269077613150453358679896690115316989970815235133479280182882728063583619696484704109108583,41657524977319448158416254658033963592196535983464,32886730854124797821054468377034102546341315059049,2285681196533510132657742840356426635910542473591420154500192979996734003927414950504616697195,904032306555553959089378686600246694100966922827079021,904032306555553959086863776766251526758219632680901999,48552154674371923910000,699390663529175147979565816844126000396977693259214447477607800177,55635704398676391730546,330041766593454182076882291,26773830569670458128924066040618356,44867007741484650152229848714681717,44866938387828230500183354170776950,3169280052007283877461758483831,2236876382549865697117407674203245730881271282767092190869677442031417355884460325502237187448,168090530201500326967235255770181145508164921728377,25742252758785273915790164741745907704244207051760855091121299668740353851860069031290,5376638963953664965218640182768598884159415103569932547008891099209620818276972610470728103167603638986547191098378395003,5376638963953664965218640182768598884159415103569932547008891099209620818276972610470728103167603638986547206492078054780,41965017434389698994899431035885241410077246356043609283158967218520300925,4753999269073820613670762749311,1030352308396678145750697615606495841902220657652861880254498619092754792046465307063954409655013916908928,37159692092102476203906832300875137,37159741609704047619117828265844098,627198254804636720204980296591856193717975498480671547256552018501466985854481945203639419416956677234051,329669314529129429675545782333893778821,99641144959244673153506194373277992259805257353896357239627146,36348613582981044467807019990556043,388070205934956382462778766,26611551472500956498200064340237711,306407824741546309535357716898027937169,354246157618966384349188643401215679913,567673484587612539597580709962272652582287143066847286791171108247127999467645930178172197676698964083398689245208055,265865153430275555696502343447651556857,4009416002154515680638623596443375943768943921601257276635419259089770288728415738,5279133646005376947520297606653,42090562382721712225642074846662540811777272082871593493509531498006491460820703387265468177850530656628464786942,5138008103359584011919198589680485938937655283553661315125670847051431073099476027128072574148107301805989375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4265873775136458979404765955235177631345445587802442492914798583934164699100447055284927647132645099106883148561448898563274982259009093179839771206857315240096848357268767028138703605647655275409263109060068168543340919649900659433194321668834206566253605445123609919410092376039348628239712157409873752943001271750823408021722529046356901237081962510821163288541767969715388125116377247739492622752455269333285302306405072736223855007328067971131477936061010327388739740995518734630572476572146285810435083625897006322746526650223397861099916000595880654518011937270905857866240981779471129191295434166270731090472833272753036137017588378822769522139507326917561209191159694480242809504614262348149713026821131277237337602582719868117218647596209367740076357300407423773794600378110663267618680692861309293330287433494984476182066637302378943108592393490575502764350965446558119458819041532239936543450155847556075867980434789847545438629016351530807422936663673607051103142710000876063794249904953364868292563126151747015275797483967175429132859758306266259060300417278523859766046630417027651673035879603708754171438940719908087582158132209933212822571846581905426759432341076216101601949197530784943014738091315520880587671070196415423658864289714025494448334267308052405348484286076355830950061337288070498609099945494513837884021537982675679135686869058425950075400311940262270301167337011113505528896136227136474115254187446107950215385553149162178372233047074106318697372144725028117317837988733994345418957786535738239929808473926057702413214568219103715551393622965088973161495143317625247020174168184735861522903110546932423033530569208259862915219007713792264603422381171067269546716504847402541928583748602174560924240328856722550535253101945611768797806856093297089101583611997722920966757688307745442248416798027468361376629958201251085532849333919842475515728606939896513117744290318790913653187006694672737747952497541096218792996722640334200968959050111990222228593354277896037675925120305089498391380311483430906428508679894082090340075102535746299852546171535066096765290573929434181221666567660332280308386746068532518418986506539641830859781631258871634076574436584662346412860549197389819373807922572751171383775235169273083868977906746564100892322714182262226292578574152292498206160140268798251740515592419079020867768832775444160767740080081891357025756337177551044489831382719103465011878315565173717258574079587796332624848536281781941490018181297939422103480904348873784881881546487821120208112034751155689175256130697127064118368536796561176076538577573941265964061630272434605482501878488069316377474620002093580851100618956414591501427884576062117319327432957898506983521340082431660207419793642856862547166501970769953004222368040215001040875361269620949695830212379855946398450847626109353186970996501908670657104806448122036990481148894534593492847342680222712793630140742128773129358509841455666816922923033046991802487115569329088464390800045254271586487664492699749315659848015088098560503627658606375989738626677497049098113667200039600645815785929729521101392494875112851718192827345916066407283682432517275832167632587107593419061872539061845385443606163408601603311666906338087805857446571507947284473143568332795318763639770495912725251736710148738403257832597593648395838087069555426733116796652723790093212149245109280562978806112386581758720498738922700)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [627198254804636720204980296591856193717975498480671547256552152305938176064585889564118829507101816102407,999834466600130817667909504981141722675341968474742456,26611551490636024402067829469486848,329669314529127011234061102679575764762,126832664879801548590748746539236983565998031030173098344160682531427313897852056069316379,41948588736767976602444545603510045,101210693406,76562286963456630884397008861310570522213805966878850983465773568324528827670464803569407789363207969,3723878398533908756912188170019,30506011845625926572969730588188453,20563034847697860612042382828275382584591687466,2902234421972507958992662865102700430860123,1878274002845172221561146851626735239248305988886840672130789209679492534655165158932000907117,68036222405069095051118,343611035509124808326596102610720235375,37403288940163514773329487110610805,229281494347135595788360293232727478113674318929563173889713609607077371971915889430142842,126832664776050021639926913288574783401992326575877541932089912603540711125875169108795261,27988463665421494346906767962567900953920040822685587186231832969078056250047636873091,417060608552163325236475476056178712182590471329221732654937014510904604532622,5556073181990670771098224861071,1039013189845401813462401385352173458844323907303919438111604177886443120825984714691915653008,5437233356366097427943167074193,306417640625527110510467988616661901202,76562286963456630884397008861310570522213805966878850983465838904533468777691060350748558703183634326,42090562382721712225642074846662540811777272082871593493509531498006491466266550485996268509137428182597573386135,126832664776050025615845077649112407478480737087077449282078802498218703407924463366414232,126832664776050026941142135912903558504721864734788453936733548021468165434015735997374361,126832664776050026940522050555130457438231869354597329063326129865022965241956710314254234,126832786370714249810859803756694494280257959297215447072932544621491019779320906025901979,126832664776050026941061256072902106585337863689527395044712636588200543716572425166626716,126832664776050026941007336179567805305748529659353355783365362299355462571610217946128285,126832664776050025615386751970940402158955947193081926233602587581016748833041047386955678,126832664879810595068791974537639696365471358486535106585537269965325590866652278326140831,126832786370723296288741272075094303240963284663055337530267309188854053313234506621231008,1039013190695334286055413731649429369372697776566465243156001869511216528946739121940789829537,1039013190695334286055414109095267539926097917355313977620158324814700463279596562045938540450,126832664776050025615764197809110955559096736041816390390057891064951081690481152535666595,125775428271074399183126646861475794294005724437857767846832228240958079893376566875447603806112685988,1030352308396678145750697615606498381798819207581409019197596776210782381591388924883934714389542689939365,1039013189845401818891260252172641447234279243844232308559931789222969014269305954345586630566,1039013190452500674528523137488865256970985321817585398645142171218025048821397212149867192231,1039013189845401820700069530333727566941128152152518302897825375122605953982373360310755106728,1039013190331083868762869079374717801506130004839284917503034402730020606624359288898410618793,126832664776050021639926913288574685298332468332961093586031002684529378532528550574137258,126832664776050021639926916580186671450502109218696278966285899379586833814485127682695083,1030352308396678145750697615606499044366468499475532612934159554805225816897850253241044009991868174671788,126832664850160583218461696246991551016684211081857161137091683035971983261626022567714733,126832664850166010972644695443652030906606493327537783167622884937411332835876393495666606,1039013189845401802606893019353780137884544062739428076867543115482640242126836213950059749295,1039013189966833451469440194756047366066654795585766445354461162360681325704567746139690999728,1039013189966833451471207365346770586648394562405566968565301528045200869285892894437088010161,135618089923703613646759004219776384497130218205801867046864107073716841059620268462788617586820095922,895967623866030263477014075295365605883230712178661688962586195201096287747472036212140519683002449633203,15353445833871386619033109773157108838484118555119616910693784073295967237104839251876660314742708,125775428271081361829890247630258153547174072877732833809167248548132976238745627953855467263163998133,1030352308396678145750697563731643066048812949715731329041976836540272686690877563564046374446786095980470,566463966442589067256083270287512086688044764321800303245425769959858181530404989370585385863924367176456264285790135,125775428271074399183126646860813132284900495287024749949500829228815415702042730874148317617992081336,109371047835201809750192045312037049351806781844027137556608546333085285812717098887834681203012771769,150928811606079036313417813262071516279476984303903029796981869616267869344725273416616483683148341178,135618089923703613646840523665372246509206416702492428784562989712225849595074168962584957932768698299,135618089923703613646796059503105157536668596614651800079107480756887278457661669826027345601007558588,135618089923703613646759004223310119073191818035371169499510090824144843692550158954733256299425931197,8511596055689562289316113882666704621669619723356098718756126057770525742415747407042146048516030,70348226738661121598359940771503862133236273124568283393639441517778769585662513168212327611056877030764435316671,69149497586994179975320632209829503335532847007766888410587577050307408439797915689380416581741677544186742677440,1030352308396714813393039563045713885213445503054027666902986980249548811183046893302417869630352797048769,1110983392654980002994553319449440873847023656418036558500774619133284411468267538352618612280399893733314,135618089923703613646759004223310105593218484460051272166002547314329506873977947684447015747620806595,69149497586994180075453172662527501392144563267218281295233557409350170776068035617844383752908256673337824092100,126048868002777936477629306976136791023710101945644062637501360670673296688122998798685747437344235461,7339766774710519918403699486974494606585733996874161017938360089705511730108466087734163565788959778212519878,1075147203240254600321609776440477904267198201814621680454744013181942773282560504110207117326730353811399,567673634967783551357911887697853532070460497122226514606004240940176842541243707694835166567101834998988778013564872,1075147476780143288743318320628496740845876980118853733810315107559524998399582639044469845047164111265737,131243588474137588948081533509767505063038967358428201483326446482588622869126479733689670227651043274,1878274002845172221561146851626735239076666488309861119994654342638657906089866377247437463503,68036222339089807450064,171577550677000481650563342418495293146820174151834539314212415188004724354490030851343508486518516159766182742957758680782467812393591349247]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12469119963440868910382711945619458624378119079029544733389511940747487918081018086757175361413594043574032439685364473928896757444743000638320847530771641613874058442441018698285891485471603464866358116629892807144789337048016675621518909494269046496525509313628601053765907178518221082275836529618831222174176448621985765019274538783588913361030152398091042802777972573559322325384418570245765334363824465275364417724750648786886990444713037767779883622458604483128944491815183889575766233034908175453235745011761689374354697950427467500312610456941787466465674282192991150516198231251554717678551406345099685434867761292312088004035211076049810094240412065695008869459183207113249443807597427024543538029063174800073445444780097484293462262669246530121468249147419244381719053437663256636759132724172093689103743924026476147500114499934403666880442509956513557045898744815175468136331939438939140495988527778337807845208831216488126206849085145023943335303580949955435904870030349676157274453968920547206535602518319517953359254292527859202800748382492362534038868091719703553579691342846566382189754214724095501202200021366548255440885625614684556850827645073965957299414300416515333818101702299944351070034256459693933483032579557792663063119691308464541567405542847650673339828516960976993266107543385230448838906956621660554828166432452786049079373254494533724005796141154221673146545643410224433077324958645102804519848884119201166214574823312682082539202270990214908222637906677852708363616663286463639301325426706491113829770728673837661108647306807043424772360836220353803052770888607290155371498660441102271702301899401173312289799102145757071536092192218656480212219507285937729301382190902588127325810951062404980116358975906600709558886049929055937410542721011569743324045226296097450018913596210750025805979620664340490148611753224748683298527296981008795084314377894661794656878358458418533698795647609840233110869301956559038184562206328178342647119419645210355693308405089050191843061716477055804827350980382953929492977479174328975332769617295465409002872300467825818118874388500285069762466924055163786240244220327804837174268752760015898992142361323320921063091203703753107292626966894069867015415950834144167158408033616119065555227737718714614590153855281303797675414348903858012118097487321351815031271852372283012776229891466135625960580795606388459112370674788474419484509157353240346791773300524720246348569891183476734727260469129319243314939969254038509102448900330666812393856457965475515956794504121207032727802437906794661016123784576022423809564799967461229116984225299919917547845123989808437671917710627632471615801834905444590446596141255926492306589392636847724677976889543790167889301443696371586931252811765265565064863304131507631998624549815065810601516617189168059404170630688048877423389989906683567057245321984121002004324086317844383261582904929501674974833113973074869789455154345108532602591979954588952422470555195154709003819084648415853932785867591468941269463619921650325850960548737024263393698009473778212276455787829289021742682791020153897060037953885)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5376638963953664965218640182768598884159415103569932547008891099209620818276972610470728103167603638986673309480667684905,26286993318060046896767403043168391,80121943577680312277326693784923942585668494189748476761949422294940133849197123063506590761573083435758275109010,3238213283662943789409832118453604675730127493883231825446001319574397006294275996168053044982489497328815995190736167083,229281494487936062202288434036466703970889765225070336524449837576368455908814682805346527,36348613582981044305644446177337568,1193853674575621185476013193575672596082751809281037879586249394849777519473166608745480835304818416394465,4679299414620781862582552197621281205372117222386841886063125936140531002912784998012662408108843713695949029,24989711416489013764852949767594253,2052702877929124645903210152585007542149392,69296098018528265513212708990825532757465799717861466154832212909713074762677844453605199742426570088075801764123,1878274500411420114005711271661177001556807959390150867273170603208573874465509696004710375719,34401264526974473574346326309708073,2902234429354998004483631879132554083868978,229281494310077599354952152588049405158590527835348244924284657271095120280813399893778748,10073617124970217904925578328764340599549848202184268069777988019748531420219148933822645662169357968700711230,1229689590450466052846632135000906147441892531153039877576767405540814186382232791292564417598245103051071,329669233399488596627505512079257248064,43567289332104868945264483200311617,13470597561009150948235288445588186233007677762,3416560506032870271221438065317600259508823081535842842926736251027104274659680592,30343732759337937568186120579785041,27988463665421494346921577503583791808299435545328603340776677591868758468817774354770,279024077878642755719709696697513541184453992792174733425359280468092368916828552955339091,36348603698803543262541502466761044,2700650360008630399078143810009253228749141,1379982010378432347502170766946822402795121008436814175,5376892614970221512096647443548004236372141877520233474639342335144891405725049296764116909963986490444193518747838947702,30506011840789780320482649636118984,1032592053138819282315877349380172693807929528795432501956048386495762322492570619532164586525266817425880,8458994099313207560731667246077907829211121831080744178129147820212067093194563193998174088542898602094207479,567698886497633531511148805195424176516515042935693707741665535157902670824738552174045688878335888869735409633042943]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 49045724658794703185976303712190602369101845525012743887698685482958718110018907623397238873118846900888674390231202874150311451023918386009454750342741267824536445422307356927373503284280935781021734773854481162687953651422745956001924097715666042126171742213820666964495825157125357198260343858957888902121246301992719582089742496502562060816429410660747979135604706092504564700192030995668203384471336373017715572703705600090202002938408677824959944097115908944802403538514344057726504306789989977471409986882117937896312700708696514225923337029570116226083686698877426586378177767160778798423243514121737073536317245617687737421705855701618701693228348429157501234950153488163674271410973179948423559281790369923779651118978061188977469274799556144538626889278838817862142035619791282281649405099217401039741988897459897530147480684782831847304010670982572926007166751885391533650466369587831246833200969528801899028945441121958744677100660840406569478143939890378337636893838159286548204050923432205130707293085985428260613997358573105116987705615919408583585289170257721782414285980756180236304588680529016552769777310073881157875269844353801568054241259800400832986093685603647403354896460886717134043374650792596521449893918882248762717922029735059016986083233267264999910327083536588259251759117172115261979712346488092502706339420560163365484264172873200332070270142193112064035493760892047826531239685929952466422001719382553237445259293239115325415195612913215069129539776175239934338490876797556806118467622855281393259903098208576232670486819539337870873421697243858259341646004872067046818448386898251785460710841677753496578038620054834668307738458182480098192571033597028871769895088648672156914958204633661981338774644642630488734425074142492833787031470862966711642871607826867974241617008211745671126486384543550124710589126622708604672078817358244071640164918838173556831883863331850114771674142685658001059485755939673043538018567491237093309150610458642714054965208927433488330938938645919463544985272526259976979281235050754341566653804120123678474779368976266340054197839575252635282300120963051757933792148790602301673545312347187765101759303522223181503828532787238620411899372759969230804250242246669460262565538646885880731162526792036075147569156121947351227732101461397134516960587480892000651937581478343953725975951328060325386968956020803051379471570153091742669670204793591167280625352412688353969312854487689853667545932774357297037539815702745644524964562346825505084365332617063789634749545113689998595696532945346648521661326524066150244209027308471654861540044899189349225731471317357602330813046361727268317699201361345980019832157376228438965613277117911930901359128108664080254100480053319762838873298313849967112042832383976493774742956490719306945930431467350401920212123808992)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2700650360008570969491268022784478535918084,99752125782009489842670684273282452564096319595117,15386820631307650839028915008607099858044307205825048802507446489017246301717709711829654028001949,1111039440988193666372969000468924609167301425379352370422758604649598043061597553331941689811686295446174,2341268975356205881830385299460412090524319,8458994099313674816069779901727048947044272188745944808288654039454127163153376155779998332385292998190146265,106873886486774484306040567454420540582822118248925760805642974,135618056532604915793123354302617233013571921768215217113948622092753167994315557093018974668430877458,314022468031065661589719184203068473148543031905216098073034484015736022249927895645517955176312705494618396698977048,126048834611679238320436774219975685702709061810433104876363431326962027228453707155719353144627536669,1032592053138876323305079275034217146357200259273681585654354587533826857355557995673822753554043993433012,1110983392654980002994553319449437450540389143467227588154415769581941222683378163188311550242074868687798,1032592053138876322807756038624430504201818011127081439879752232670400791114898590650071037548601580561376,1032592053138876322807756038642523459964764521556816694624354227045648969382434432365723328305214739555312,2911615270624575348897297881715176350189805175181844949712137320433051020963636492632162979432534585634443191445732366970034858337279]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 84597379390908653955008629745507286710103604915197852849148902148000306238772808566414342580790379488500158767615843346615986835370741028524186254342568567509302704718225161053113671772508287868922799422527906437734944292535194817468954381480016966552094477886823746421848894601194330223842540541701755354308347112724863020980436236625155503697970243201410295685534087216314313534234395882974025551921231359932653146634521192215416386850606426245065870514750983949307226181232177514308648075566589564879754781334924260257621607099516583752379546026437866976879050317986808750559412634247491254959027351174502263396360112633007490306733215148800767171520677617677495889097445815322598983301762930539437390371724291986604254348674727274218316539050900386006124536154252075843950918922587532949529747543681807496436873534939531463717320440719872436268665970944044391130977556395420902304638748612383146585578647278612006318664696694003850799932084929049300556282064473761411129792070048383906412129812066631638121495312885905293047786120285202249079600177088170976368389686181699554142271599708017873218249533443239446489837748759763902417070286302202761325418586620025980348165892727488109581162639884447522858473130539340759570972157952254089035014018042257582036282424764446562096722705071693603852032861480727902887346992875750739320347453415042180930623221888115313865843298273628593253520117851799719692575544249459292589870020535704838202635746592761448978922242617344909570553376740942485676743901263329896678663161480815523295026860555981333904214978166276336149674114098803588316296187063084161286013097880241659741988509683031180218885302875456491857975180716904851561315525996592137955112844460200526370972280714476110670106842621506529682327032600649425092313597108506356118596041554668816229058720346430534978828002796948956896736974652615977815265882158019228354312932964802111607398471533448599555997922001330320098407950712094136340428106755470300159093745804221948555030113809837067003743094003360479277638240285162850931634037536465669653694843473675885403481971006410678167993716524358369836073646259441638968594733829029603706346814384938557784420600577606448739743994940363926706931926167829543033502911735691573588476948998960357922612678348779837393895786104015430277945957741233166176325850653826435185210917265900569408694817835747059682212131454684018183202581962829360318914712582665341992079713117974705370497037735487449763808774833367796362585391782815109351686461391301433450691763675158950192883382722750839769700064460415813291569782160945304479465739305401275772438136775133709994151266193252902938879117768582195456779023762774182470712228428174453663846839950411563722742930939733988704613018724470586705433667074606820565950130709324)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [227315350220280950139801021908056220689,5890275649404327467727547843339570455518928600000857523711604371009156241678110644169314122752180736955098132,4437085405367838472092169282583,36348465030176330060011458282923068,329669233399488593970904145081876882741,26773998929515800940641452321514809,297766625527204497327623638917856634170,2069001871613459173593639282693170227160379,343611846874858987872655140025574597950,12176773166749205293149606638955310836053288394,44616326149135379526449862042310363587648903062861599097948036548540147147,32454083870705731396463146419365326,42090562382721712225642074846662540811777272082871593493509531498006491515267211322611407247863371652772195837391,329669314667782341738987399898625222096,9101175952629596184533370389432310868839271109360320922942971729719562736034441965400062644270159240146036177,36348603698803543136440712900683221,40323955981116614064259348498621913,627198254804636720204980296591856193717975498480671547256552152305938176308073855727855391921165769483739,4922357907851473458932661790173,573444380992426457156742638868857711386652202340266639141240144172132954319619943958882046836517560755678,45434915210391619867114362443507167,844453494795883728629052197806995288695775111712432552141851095099425987812549477103125617160997560231396,489430664676032717727171588738613201352367776769039075419895781125234888189414,18056804426208970589512275409364290375377104613987189057550360992488180204985676850714478267246056,8511596051213531707768802212565786198482161498052752350418372385782439412451290095596127287092713,69726994888208894274077611261725421024996890473856549006312775467867105359806265956975156948925261290,69726994888208894274166545014013862862278853470233143601789767438120848514890008731067484603416684011,69726994888208894274166545014676430511570747593826880164568361881556154976218365840363086928901416428,1039013189845401818891260063453014777179800681175126699422517073762958056485298586620314887661,8511596058176178471369570994925039366830601373118714685438679560678784781512368503459584338404846,69726994888208894274114670158698112856020987792542987981850096928425948003528688842727541846822725103,69726994888208894274166545011473966263728924923094200503632649410531303591272188750762750074643654128,60127369418428579572068847947638240023512308859507393669052273825931065132586831505308449953704839860986925131249,8511596051213531707768801549903777093253010665034855019019360243118248078615288796309939166488050,8403950132529746254323440351421249592752767905951416964930848399174740423843113809118069294086926926576985587,69726994924876536616113984229517277488574326088880848991993806204550440172858427214222725413523793396,8403950132529846386863893049419306204469027357344301610911207441937076693963042273085240460666056077658400245,168818069609390746951877400189018272220539120788982,67943319133898529155659278192818996330390754358603643049210478244181446369426920440276532846109436631952086115833,10202053047465962290906823371771438465782605727389770443545365459034272736481047744917204413871202981627667963,1075147476780135128662683937340644247073622797373024904242461419998278757370287430183410177917361833747964,38944762012252443229207136328721917,6423180905528466781910222456923230558834927102,1486422505706690099261426303436771876251135]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1531524877065291799563589478247944410764669743936091354367218422912418227230788611724666995500719282313218943850614478059699655719095060697730314909728490381020906384111352534955681179785082854690178033275692788879763503766457653673357232538230402790332128676731124809515829835548444571875547076967367416344454626360789039192052568342891080154059520639748713503430675647714875340478525626381867180323498300073853973197512826985688286135942477233939684219163276478118135716667271187332516058261190698125204487773174463095234258083533800216319761459230351264132085601319641702703845862798757455950549955062870838525104773300657138134804676695969185640108888676275191879932151305542842656632993355435336543728539963088483686155762324352017147610987482385255103681776777048771470405521563018827752263521993640797930157485001865513186184134544687573411585182147128260712722888478253807794521200366645440859655654755499692567098682154772096520310882958559921936252389168023793744664296757289626826629238696586868007518783719738484081161322929437581665089002048995876355077427018667548888260998799380307977897256845486681619214065233979307232926790204075256766635020424528341079277513306026944343614146789067787314382875345277211720553999835347265583745575817882978966498202406297696217341850431725958918150428397488124244342637400231037927701919712090557936020240189015034679028072208294713313026702569800058136137291116781029588441659133740712114660190809489757398153600840805408356473080579587363838575163180475670982360619491542282184112386762556102480961646986588566768791455028317095741617667005178583262891547873616092204905242881582402201082789716216294597196217457864452254335143587220107384380579171537204940261937342454676017580295273963325522491351191448351300104177873119291546956974558179711307231250149750859841100066179040394447379335624404348769493846044078290006949349208973630643827998297984184949194453384396313004473586819036041594454997845957040867572761607650577489573106384227870832992075528767022082791060425875121867140628445208419668772523384094430026162461709506462030485485959033397900974641778215292202810632501510660570783826613139375884999804244853664273718226906810086170735326059923670265538434244670137593511482168561116114768337057520212762209107145290593967562408255509661096448159677851605740001280275677355871469698551640904327054622087525368484153420553551072774485374967899157157102563107068015018380589815248115623880239281155892667731728736469498724579360242034286887817089628134553123443308168179473068611215427032808665448686546589734371567834584930296421014202958438290269696920992865252695544909106173607529948185707727160264088642264458496209186155810358835334828314879847512034159442734854847783912865696349492537552454896552916970351478644985073645218309411502412310732769672076375265097007207460300587368910890621848473996144240242529933609019970313763026612348935729906244556002974337168045082876165142043509879697121700569591964648856)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [54886124713160943964457022879617278806393567091634496939937406201661662721,8511596055689562289326970826595943147427847286636727210484975052182449219331902405092576606660099,2232718760293427994169121249016596448307479194004885654303635306572855682918049647544036140557,10073617124970718547264945182624702978029170199011731602373964905405810981985026947688255922525789054973355535,2285681695678124632412100782993700035491856087645418571763635855010023066263523496572485019153,289791419692923541869925828683161544212,556591670344896750843160806951594389169205263852172004088490010624656435174412717767577851476339086419915113945474581,24989711411647997950219589423769112,135618089923703613646759004223310348232738488815809424169138330491005569608277750549599345680113051161,25151990495518135063633940775216666,5138008103359584011919198589680485938937655283553661315125674135564017541473776116189679683716755116011922971,30506011840787713978833449515787804,149024512430268896561314660318282477552450409838320573705589195849082726816767910054599857893826536993,4519252541034482016942742513940725891589856522978592773451716509878533190612081256709826355107583472395957659174546023996,571203542257706451638543356988923486886841800063826940406179667353705615808468652981412321999828776232517,69726994904505182084783122822412505216029332813885008704526321837134221473899215928333345855125956231,1306821211143746760271351067943078090811220,126832664798284822614446928466909207003369756043128444823010095586866702092936681251841965,4679299414620781891103046009189616988495580070994741819529466282836237943078726353403347251716570184690018234,3793058794840349670641261695310982913178738423267691476779032907445816802727759351051088332604839888867926336123877566411,571203542024082869583540290366013352451705033921967498481271397767875125674941518174130620256249018689484,40288013329350044788685,30506011845625926320794537317672910,103082702001450650467702619039896891123187213452303463663634397444945291271383781995471186530027022288,36348613619248818930129711698061265,35038538817942639123435816057679390556561224484518568789798221721648361957572901749777988668729978928293958810130882125473753,1039013189845401819795996269440936204398967341650342672992320067618262956850161005380547749854,2572474524343367138422562208209187994825909218277076077244217397916768479412281622206148539452834588448314077231498504160,6917763029367879504929195604434905404995789715148247467146044171054497692160405316428805055782892017094338532,8544987156873789288240200107986590683701216889000656966316265065845621517029483001038685918570470,170161873895343182293655430615535396840,69726994851541250960721610853289124843463229286145295223162633990790029594209827072512578215592699883,2582563900555196542855478786038036277912946133491244134757950319001531813446482414033751646332866575518375717083470211070,453245636438880584063818524711346245102390789203437961419364843784752455919615]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 25608421630940501593796149435551357385021067036170863256401400763756777848317841777421876450984170249624591526232216086304613464865472944101285446821575118051809899622008908504437638594620940161743821591303236549913211517283999898026453907531320276166223696217166818469565764322467198381945183079622778257303360435636493554814643440973661570377409347264653515335652359802548008431856533588143193405129395881824840546598041276748938462518293323026151825344089886445135925387375933229479316995166416160901141228689961808280192881788462390506640430709195690940621421655672834602339860255665789032441314715583450814453800421418095624079324094864173411988680248337245178554509775782599069689482085109529113759000415092487534737262553845314483131405757692035085374144175621634071184765900883549475690656141222024790569807845125031633900415551594263702682436884876741539233442875108746681944462320718536100977197373365892715457646331833481821994312043710901430299043503385655735520656193753257872955962242726398080811190234556995711598265388424648565963054254151306476354134031801669225189370390234316745241089582366969964070870391981347405569648296547976001949746138947167570150872315758113192873099696903163767436363788488452477184995928446601541343269805281779392059537653005372998771309246316582425022809415371278573531710847299382922018131591224625402979223060507786762282586827561177376694313552287318532394626420718105316160334324621141231531097945814815499734353463472666069860062605289121663674234605867691934749568535380602806692510543440636168714406008451606430800539982193614470140951555763942781494450440784951400417213361896693839175224975196038963743649943252814564569952454523982000371029173088002868752908731366516479929349220155231834136948898172786321899455645636904763237394553993769691525139439472008909888616826795914530487113914837447541267470430817603363327771416507707836271075423068299488544329346007766471161905631122939037037392990864150892650148314747817640441370271878423640212452717794514114406262962969971701346051500577062085107124628903060862581424488651135068701251211564804841229740547515895956799592491731295264999313915314498529268075490065160465887073260085499683993745756148014979345915818900028245644775256048098419433094408471406594730783904510185332948897413888870212536412911925897459514895531473720138447123763561510417152619315392354255416655778229553393559989614270001078881552265972399200219274202245996460363538875713985439875594392615951628236247765048163579628958955305062186597692561466441016627266086490642013580646677469066352452267551401758813956277676101075946054549372036620645375786474002563713915657967461863713327772016737360055672670139383639226352965847517798295697831043046812643501206031865095619849492193946894612953767017095148894658929302270086863964853147366490987186722062438958582721230342967962512482950785341429866059780488536182383306)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38332820833692042313439145911298589113569844555424247042619191627776343726759398434518329567525158038943140259987,76562286963456630884397008861310570522213805966878850983465833460015598042675644936754839795160688847,70000534789110081849263746423728403644440619240242005106338497120662704654774974804283334083087542481,45370423192503453983933841057617794469562992966171463112815439617148018526790007856239425966745527774805385526627890523908306,1110983392654980002994553319449440211279374364523912964764211840538840976161806209995509316678074409003219,627198254804689684138168636497041410975093291340206967906105846164912859061716132847126502039935816673493,69726994851541250110655745773475201554640943857960600800981455016855700499374665773625922535802644726,42090562382721712225642074846662540811777272082871593493509531502026156295713619524178551041108546624395967310071,38483200975584932310215812714081711749767733077112138146266331194779420847654175836227928846829611101682254588155,573444380992426459643480371114232580224419971843828742942895146993127291549547206342013317877632113682693,25453479448251196646984339024553187944079885006530735270659690510409155347669648382203560278317106540461461645312467841165574,180786690877146625427060612514128767247,2085256124882492848205899562180888084699838583100587564311537888766409991644545289510448346906891168712379400837297534978830257727837,2085256124882492848205899562180888084699838583100587564311537888766409991644545289510448346906891168712379400837297625050822805137758,8807608129782867026968637027826152683472156765558938108127212925380627108841340818221605793592579490192664988,37159741618167118958475365855635870,38944762012252443265240331392657829,175401249777137180528676745682063739122599412378029,3248592836820578433420333689262,8807608129782866974004705053913695704367304817885820025184366874331758054541276994256243088082450454495209931,39667887466869536696125258802140888074067555335171211083830623069025086332890825942441889794686052006948463711422078789986803,4842033775795345597368966636860428559069194999536657115739928313025019335163099299756781439276582138530861182082640620022,1121691652802420556894952824458761134680568,1121690323574424769561228281422442504923642,9101605983893634203472624805091798388816242592535136200444911387436638812716157329185846233850318550026267135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1968753928672014624830475965303166748657065948044646076477446304358612681144033788894312483165462690396669992457757475274848626580299049340241906945865205261990350970435750748655503285570796928976313020738252417084882253108055617055293657655807449884651820557411512917633247975301124466635614434777498504933365190349266354341056975204352518304503224681312364598682385326973317419401322378685216868725630021782624228377829571043345132633459785081408208100132457124061847748400014011635042194920130968380761582644492004988789741960889207431887848706304851384601576885419426580528199583667888053818655718628934777009924784478153835227279888089502106425104498682892736150842066609183991021974871126178588740318126562482847462399073805662655004093551113454186308342063603546267313245749301405501063233650876347615468009394638085039201402199532769548674422172414938213908954454567898614965365334967890622694486367481704134550879888552977695698158262567654814495048761454099858682418862288617263239464620016976154233632526801240315918617554027408434479675101315590678306115666391213192525500573000833397916289210138391642001503340728551148834490478568524058599622979731642934296091009371092562580707108802736534680810967772913394201359149975986392805876565597698933207652131974164774901660233213037718498824479051660135783212353155414086436136850983801651444816036799210651984137679214202950092368670278604957190638234310304882912603280847630103968129125233468758959827011897738954001305220099307838935433170043758694016383114629747556446404537216572966195797225740513907361454044296259835336920395591593278913506744805783129700976238133083393541003677303962164545436327650756204499643636056156036500930508839917606171963946903889521675130526741921563283719983108835277555677327313960033637514995929101614065776773582712962562294053557952652687340231471438658960221968541381063703350430531085041938087590475732667446689098487938830025221767416285842159245557891286621864467962827472570959641623646523489348035453550614541967846591602676641966756488389101559873615333204952601191423938018580569465039534152178169494694641623120696598352207426187978251079726239801993057680050228541389290062617022602938048735141084227740623773266662012115132409346832858679603539842697927408724546333449079163968581342244016904608104925776940668144949280361666901909457284086809857762683966871360356755279409416118379637963196025048708986003450536196870554287010954442498463036263827798973306650361477084472050548238462476034803596222012393824215192770708122142897433154423844187298493897347602644192404647198902940879149494973485481468707029955203519900006930245076286325630894608829979080978890985805101785113038149991202858751844564929771719419032745496352390530294299359138655406908443875098336290749766634516028814764133304663704)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [45039895485183296709899062777656166979381213155403213778445556926534928928998962570199046618315162848372700943475307167459929,38295645676773518269187595619281513,627198254804636720204980296591856193717975498480671547256552107753450435304640251490592752934322763311870,8511596051213531507648406466407787286653125137742925302277658720863959079859377089720775956605695,36348603698803543172465110799100672,135618089923703613646796059503105386696215267395090054748735720423748004373389261420893434981694679809,70000534789110081849263722903460277314588423827385675216607214425197069426724733784383649806618307332,69726994904505182084797937877013101032552114505098134108897895051135131271068140480803923885824256775,70000534789110081849263734663373484596417223492615927973879990958451451543735065786585609297075481353,627198254804636720204980296591856193717975498480671547256552018501466985124235955593629310783884871445262,126832664798284822614446875810763372724776407084114602987793936139319001782345652759866129,34401264517302919443476703504214809,1003475371490507827579844797440436511800051823704980952235996098686799603539210258472993292439499871202154,463019872417034871904450890540891468893888967684044369724003040447718889287355336678576492862576604872937119013776235,8511596051213531507649311534005454452447079298622234889738568669083432352802907137073374436633472,159521964096906267765309424100031900551,1393966071032206863317590806199257819458536,43893669991815062738214028346076137,2484485358861823765152116385546422420631263217907983200197777553014370012776081737821160401395885091194867773468585921469965603548159]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 92326169759678874703323092238133999340552776108545257135715011086090611540553068974898861448798959120879980650023079165217289971257730644484660110458879363112592125815590415830765600721083832936985726226375925844717715483717975177703135186799641818627369631532280456865815158530901741437583657382038366721737732141443295150146286957433556419085319470507500746439482310793997129741867651256134281223377478992811952234705820794085435174941350802918651482076099373841762187896956238921148342628452332303390989976274768885153592456377009268938913712567139930173539543646352698887658954738565834338597329713796437353346237898599081926741388555228754200893315011654029369179146424815183246008263082363365561914929980723502906972002856984093496343284008623398932104478964621351712622530016422492146828197133774247279831749163628580667005237637987259040164018149922572793830502890745143134056430259810796534915821923004922236691811512626454169923070591256657505494239112047451006267147105323882135503696861559823995518331648726637730785799833586294415902709318941999565254995286032872096071732578025800681349808132712667806099930023309969382455204077440050504890291890482039116989655608461282454040158294859370838159994172340768085694447837306239244526638370530942085943220469084781699036999262517627914809645415741021937340833801122059524334250061217444717807574870897098555112549512045017481964870194430968887851084911176170098247522595254325261229173983964555394769063075063206507893508084002532291215497494699772056317149892896291700070002673251295281175201593985233143968609965616837646006172847386958680146629095299610097103986970210919467844137074425454238779690909296895444954852763740302088823584143545824309906645162820552388750491869760746716327107674035874591719088437360624283891614604585768722881300334393012963730261653746673991765505090096380128245380509921966156560335048035350645019267167132784668741748365774114677205942439014115242331922369553162756907016357807997895825327195483390775917153439988140118962372756403471946294835137025189553863893922922663766526431798244402885091933845217164204946410828713927401353508692751503917003320649947023860477976194546032808769502869066309184789122369642392242110610755114301962952980731415192712722609003765402053574916740293686552490498767255388734433233637455759627189156028909990564340623021011715957319087390268748937455581081527802594140592762450784482736793293812769650065503508390410659675865791964472356296429805310801720386013147244914615899784065120838170107361028200066330344755374123648052891580864343776225255521558363516384856378814730879596821103377089682658577343999692423009108388874789975281113152376252179301221442183837939846646873729024799766724454575529817764283856471614807199155765001994488882612078642613244678956957887225790136065556074665429024171955322538460642884651000636665590568599484393638)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3723878398533656491556548160533,36348603679460730148707435671464982,4753999269073784573876480519191,3248480404210434936088977517736,1039013189845401795367237117481419346515274064665884436313190761824213754570174433253553974502,22068687843956943137421666868931817,719027789233926692837835430095162409120962963867292178187451660892965902023036744098197994899956241116401,3179183572912907672899575459062,47371563053654512610551,495763044205707625575492484694271843215743693885069814975119320111906163174649,41378651200961074779814674208369915,169496124042937527184234211813264665854,319700023431101727580726954712731430145,8511596051213531411309388220960712694242065610514585968357031479051009819583439470532840449486083,291121621541477460303176515840268512517,36348613544294532688310568200711430,25962722379003040868005932969012489,159517501897453097896885473851262938378,16554942617639601275243659607312636363545381523951072541584486391293540698818242645848491292732683,38944762048520955777487551446166798,719027789233926692837835430095162409120962963867292178187451571640982452572888351005621868517233940081941,281815158925743098524559968990955744534,13384332785132101193666421161026982193347969340423880517749666267454717307668932492716558484876571,26123742508572972952861,291121621501903273450427572234391072031,15482310327383114869869817693050910043336235937161012696916061738548450311115936017696,25800760213831722304990772684762402,16554938541577748472847473415959401271744242389090558627854299617816981888120711804114812509728036,25962722379003040958084526076079397,40242836246231619833434049112190249,135618089923703613646796059503105117090163765444249092627947334038114243618483017250325919290986966314,16554938541577748509902753210728258697020870828759017436857846726490992093387412530688423383641387,16554938541577748509902753210997864748522821669721138225244232360251746999631583098204114091355436,3723874771756449818464516484398,2069001871613459173593639282677774916889904,719027789233926692837835430095162409120962963867292178187451705445453642782972488324734806731237976288561,279013817936219498615447124066946610828923641795827654249003134975559744735699795146452274,126832664776050021639926913288574440075097763782973715123569130542486526821066405264338227,791538918739162686340244091067337628676010901734694919825129909556,1039013189845401795367237117491292976657127327271001353514187912265325691093297188620459945269,2060145019929749903983484874038,1819060878384317188002864456649470596441459902931015771565579037931575188880604037962704425435416328858464360789986450134825881939255,25800473008111846123168991139441978,41378651200962255659681159054863675,11419293828651806479085235473206099491153259837,38944762031595994212804151236111678,170161873746808514122800793972367633729,26611719850481367213785215750384962,285804709508811731431063030512051760451,38944762048520955651366955906542917,2535573241235889011043306941767,30506011840787713996916020431531337,5890275649404327467727547843339570455518928600000857523711604371009156243671952618033602379331879393967582540,719027789233926692840324504268766560573269971125306070309758744642460240191424444270392991443166968261968,36348603679460730058631044003802449,30505942510100884899464909291302226,36348465030176330186134239155105109,19473014846539531868895199793556823,314022468269594011359434244336837319188000921730977081568654219185511275809907710834341585183524481366235124676537691,19473411049014404477602416855559517,2911754666534079754208972746078,14604573000963122890918333606112613,69726994888208894274114670158035545206729093668949251419071502484990641542200331733431939521337994598,289788985546274739647263435732494724456,38332820838172898929630290134653684007689901684126329866329552122790718167731834475601963327351847499874194009450,3228691499240032483407235755373,30506011845625926320794541882092910,656327998529500117824541037935619980976491101510001531617296276758986916293575758114102551656201616087224998913224047,627198254804636720204980296591856193717975498480671547256552152305938176308073855727117396057427821047153,137394892148245466316869732586806952464659808136563,285804709479109633116561196507926572404,895967623865973225472055525124156157453345327251687054320855061919084452292045321997015455043442087931254,22392612161006856970413618113949047,1303829857518847145233445167495290597513014869709982174122253456717346516604144848321873292686,16554938541577748509902753210768705201852041231466468597004565499525831272039988232114733404237217,1039013189845401778179348871327170218470809240043890031544424563459304466634210294000179588514,7339766774710052663082993387537059977044904996310702598732461464508612101236982146442049925020894980546342307,1306803933532600731623569193164889276591525,10705337823499065193460280158626400456844029350,676029001627697357432015651743894023947643694765359486346016045546224693473604067790736981153702145674208128780053928,2572472058110490000543524235891657207937162546069234650578346065470867002112739504936293108655201464107176559683056020905,69726994888208894274166545014013862862278853470248109378556035884003254247577023469188761352656760234,2177945404801116462586411520497713007832492,159525210124318249928573527304909106605,495763044556223140177953345395400034987600021761446148563430041762137189559726,291121621422635216531779983057375407536,204715715923878002532706965746575617459,38944454995868555241400827590487477,8511596057678855234959783358918183180842595142413414366749666690278628812083545063043562735775181,8511596057678855234941689851123378587466476785400962713255928102214930481416715872138838082170350,1991970107152961167393379169854199667050392165388232720772256945711603417580333733678873035141852531012605607048699603378055823766127324712477965357514358066273685276392746949659438591]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 568482018677966037148516143666382717002206171164048747586363220425809123626765042904551434276931463805743898702703142845407075959071860726769391184341566579314154482855668535664881934214434327859038543971388590395294602098699009931799194127042880787237592877352532153808961845308568153963622091407296006669475001196278187476448411760897900521536069827384220579633525506105541102024501135838662838193491202726825291985387370391287839377507116657113130610312581587878725890692849015591669414345149787399055373222668113083952279541899490366512524162562727136407762385464561455655871716568634891845721926534766020462609219369907517915539321202347259438588527078140901598977444881603697591795344402866027245892472181407485128126944337600033177356490430538999321114622899089507988603828209382038672604208509720427794468771428070940832618470905831797184139064388634978195878682676460090637147430927721526756265324993285353647412737913922446312309465714607535476921416275830144262514308353234503299866328100806131515093210756225156395819621021233205105154229266651746923381217539380225624726052943103719208190676612784769255266718046448727891815644380993049058046099732809417967799922836949440302719614732132966156078769541195348306843172679100723485482729897829215805750798165732796436477299143707694322876950262586352254414513126067183062434430155047887941042319906158857820203928118499215799541706800355456586544097920616793538910228027325035745478374404527859438951222991737619846099291533337973208741721104553636540441600473396880906587982436269409515117985794156375539016211471744807941077344638080021578697624931397906163035278148969471577439010792780850284959654800542555312270440074363328594884050581883032211259545659642396853172140643484570626054172364625804844960646616793345758039592267532235195545535445645104416628267504736144313009145650663343392709734694190260372162837477620403854416343765726436195049315516604623297403790056657624329685980275938316739426420812615904469843757734054432768202935019883430597759962557991602848508897265438567312323185448530672955909048871311477971494464027807674611740607632412111594821862883482935559717528468550896343385295743990707110339331801216433957028163871817829527455353637830655239187852485794341477780798552627984472447600320716772609617659730326807102371167927150681323255286419404587759151993873540685036015169135168899082645463923800191914281051314433740578882937510427056672840365691797815953039520606114478066839545567961309377501656140334161025155203499502838427024369189932649100842024341745473966734633193761598915681962267425065082810984167961318635704606581536099190994242870467545472866512504714661261236308305885494926450582980863128692101131165810858041313781382068802906663109392078550801393560130157533573785004238093291819296418963386827561195267489281493365480892575745816776572778387060959897444885953394307877116450043116993808005635526946128936698338862548791561257254884660980538200335814521019019376019275667848077822205618854704314731484876455599745236955088496876500346228739220568118208618581268457833052075367029828102113942062368055239218748192372540782275073967716049118772916540345914382434599550973291997036666249455970547011802890868)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [126832664872390854879344830458791235407084668806867662280170589277521703941496786890370598,1039000258894649777138848970675448770930361980131469122190046288373103861311332710812608802343,265863855068857623359001335084450590255,34400779250852296318503275804765744,1075147476780135128662683937340644246601817145867444264820338018459245893557253940770185316793394049166898,38944762048520955651369154661363252,1075147203240197562319443805391150886607646266005471798026692183607897958054090492601569590096525894200889,172635677582330276013895097617545487520681885771713022300486854556299502626451878202257658847448680365054697410469046073365212732,2750813291853009127106128860209564910697283645409417364023383328908197679431691388501063955646281179129593856269795125692790193892938,1252389994361261591570544992900283451420238,13070103765463135331502226614322835946057890073998031695440,895967623865973225473087590208851706227120881663488154294452813392247797196191903077442370368013758213714,1039013190634625883171482517543267316905962853924540999270590189945134543656240544956494753562,571203542124207261893972373819125628874969296491824900999059827437975664885818562168154908918555575693085,5405888955625195134712598990602738311917305310872728407277195664731935,2177973983284185192088931761632634967273248,2940209146320842284436787560927086423486242,36348465030176330060011458282434339,30506011840787566422932642013622054,2020866521188689999126888413329549031185746135208382454395674034610622493489395685828625280807,30505982130226771093715440998559528,353595011656118440685056017081438383913,153394308033383475172298782135956846307627472444056035081427771345670150097119077532542207802913337133,95714558099767467838023178846665715504,169495880129076463734144585420824391477,314022468379681944927224691576897354189273864511026896215371069680071850676799260201407353630473538776702774937759559,8511596051213531359430912193822756245640383371135406658637630209933649475105880130495752922312603,1862167349004541543545250133639974347386780,2923872924840597328651607569360796778835869,30505942512518736718875538816249759,69726994851541249503571716952934866892309097975610942475229317813062100108189332359316406554780086224,2700651025758472938690081447459029421305835,69726994851541249442863314070880833426075913387375976642654104092682740069070194554975647642117320703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2822195232682940696203167891631566732742054279116878211576275990778057080878900311252887424213079215302607858312050976255051755969183341073141831405527346593832789476052160732764408315861169051271458611673139179601068012896442208453526065836412974590751163933214632242014619015492316134350817477269064808192131703724864458894113856030289696257192626229560687675816719513016261970969256415226299962541351695291035945765645861527789905276903323474477318423099013055030255891416518904232433235939857106902094452526815440659445022454198987440328879773134196038747185448328665357409144363104316971321391941999480090590345822441105042868653278843464150355927953038834465282351004712884806761303047126735968137179854244512011614478978570563863014272078583326751312459103888047395413468435549121515119638109491563035317350543689124323600011018381033876679935726268684944691232526275773369508368062040301344434743489115274165620778803393365307406348151626026934448157583046728636239193094387473671801896270997794136363913600036709953452383583042526792643346660057119972956199311875535933052904036044006617434368110449846226628663511814228180758541603056469211804298701092004211590735935652942807603163109355939553183409421331301917519612304007156983266306151288704891216433781793216189483134795413211963435257365713386325908588635751982852240367966157201034273156359687087421760985661597215508797234528643807327384896536990850756721496302319617873189660695767423501550426347889404490321935177668959674759873692881151130641065155233387803882415366841714024626373541083813766406648129349414196131626840696591070245817829318102678826542505144748232121500088634730580866160529333829289264123425308722041153395218835855946233507588610317693586749393460141105717166575642554615197190010091840153136355575664229865203474788695766516745692258438238035809026324023466880777519395152116762726376389649404487654368382951213477865951260204789157032431958107777263498132503202479187416618461989999929260031169053068351804195278634079420627261322128433755998167917919072233284925901406444654535911767787020303309256461124895905556681094618800505473413374145180058254492417145379279736874450721367883021575254128040660820714228863054425279883508425932094555844736832357755981150128146722909939510633137273278820733012180131004952031617267753967727225565397758416445881536031148780663570095916800961844436137681129566505473870323876323338705281740277779535962225485690778751487692685691643209135603317386018914141458864812511142582760871341662253922009419405035666160794136092280964558548045808520372708877232198593453065061128399926957616207134222476322687327268054570107668979953375445539347346548120447232514084420420170379014678088834704424259531825789289708883129083469043570291335355074520430143967698464389098811469126084582283709183469323842041578954610582254972736203050682497637087352274825518224)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [329669233399488596627487493281627517104,2020866521188690003650238429043976891726180515973223895219278087027927042164784789503149715640,126832664776050021639926913288574758852129926847449044266903850584232068187991996037705988,4753998062509238268276360884487,109371047835201809750132762476666468045302841779243192980976138025644673876603900010617887788231667976,34400779250852296318503267751670025,1075147476780135135625330686121835079684064952526466592890108739959513873465831829393736980158942244090122,76562286963456630884397008861310570522213805966878850983465822570979856671689690576616124672114798864,126832664776050023848539687192556072572665291096909721229637544167994843087179496246325521,4536101270715826118770638827794,1595389806252153703421801825166832420255186735115383064,27259962848024734191457989142908307359580601979431416493451262900989543062004448735516,1889930459885634139388405480108752571139404944218927637027758557079397801238376734,126832664776050023848539687192556072572665291096909721229637544167994843087179496246325535,659898554153466202967846556470060747902401142818387948533808804128,895967623865973225473998194016381886524264788555908806630376115429900807185361158460928236660099983192353,609280296867214286520520758347308639668251861268401014744144594950611232202691831133463381156072779788578,109371047835208772397096444738203809311917811324552462349644763734732624383351963137412095468283998499,109371047835201809750243920168015367007356541351071885893076150481412863572547412630672314825839849764,13350957987695533416771489906254522625952976257413351652794171053492236164336697200252764456857893,4991224191936219435176106052381152376162319247510741112784032521835407214204694998312385881490897012883829030,7339766774710052663082993387537059977597085155492078594424311481529303454257449564160835168979231919097098535,7339766774710052663082993387537059977044904991373787192257778590474819063041845340843211777371709692291690792,7339766774710052663082993387537059977597085155492480427015090844515075879714744592431253471326981437056463145,7339766774710052663082995269512374328191139221803966087773250709231159423894793262311319571288674827749142827,609280296867214286520520758347308639668251861268401014744144594945166714331976638474713608507344099062060,609280296867214286520520758347308639668251861268401014744144594945166714331976638475451640428469053141294,609280296867214286520520758347308639668251861268401014744144594928831164849517131732831008175125138878768,87771946927969566997109924837495918038729244522132088660859221758112822288992241732225691569845547314,3723869935315049426203943153971,109371047835201809750006777969257343439129068047333879019355318754018289000609444312323586601150165300,895967623865973225473998445983587563631850904384740767921507261988282910209348425952292205127690770034997,7339766774710519967293560540483183596620154890076586141199826277479754203555170241473874399204281717067198774,84326752191326328996149098851960625899395270572455505224240750757629321127857762154170818005109244733869554512183,551688214137298088192030813812617148616907396564687085769708313484171710511513293032032907200402939855488811737919801,126831086290850802873394649740655367545210202652767226829352847069907805196307224593871162,4337865405509380031889015952652290545168248449227830041399025633961481673780289180450660291888276754884827312355358650683,371897321587053239075496407681948557240196548521060859043275178435649183010673052048424220530661887838469661613207868,3046582858441140134506466571730522580911690125484530557282510261744805174110645751964145458262356088899053597675632046397,4337865405509380031889015952786743374465645797584397891284006946595688866118342596112294213443529767228698222145294151998,109371047835201809749999367275546087797816367524143901059982549701378888218392924836224637667591172417,5120215518397971807012783370562,40990312276080236364391274519924398317469199498327317998410119239138741636210362158704201397909842069264604691066000800592195,18191468802523058632625271789281859893938432547865920179052978696387186682305351441946729933877573,7339766774710052663082993387537059977597085155492078569904382827675081720523897129755888231079405964159463751,397747368002151592428155209,25962752094399687247799226938995020,44542112788769039315264634093744461,10293940816352674870802204138621584870760576507491756857599683878312918770149601279401622402719308911927734610,33331292245634130890069588435146369377961389846533035413011275457668100379399475867991,36349257348076330877596963707040088,1959755440319992370617023764711779984315203928298415006417455124943752219914284071615994540389,666200294627212588934008497583835614189298658278894961907277357229973502847151261203080028545067733440056792832913767,151204420699615930782215515031688855358837770414286261863562217091127205100817924141667305673933828461,10714348990230963590672643696977282701272209720166069741121960262521892852796705310205715775861109,8511596058176178471351476382850819287968686884945243025275620324176206506821514426930543147987318,16054585470772561354117490992489420448790689602731941814603205692661142352797300373114587470475683,1113240908809296664700783603771344785360269463977601439436580102650126289462858049227123733501474437706166,329674588094273242559072313759453458875,5890275649404327467727547843376626640271204187315140690704768190321577149358998169756750070938790760229745151]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 90687037241346554118878506377099517532626677777564445563321360655358337485972144683063495303546245216278201587279624985508212855450338518098948617719433966686723901399734385069595366421327974030615986364627789895781464873429803345678522216071154978082474485450570349033385084283607621641311575340178487323536844943525101278814542975116273018701968006581989508774472417081697587544797221028283815480279187090588432883486940322948329923516718393596624998860141879499963242898917734426478319941915954670008980761632756831099189683231568714333477381939382277080365070537487455916706589129020032526464942944181834285659458799046488700024790057454530426886659153625556117548704737367001118199426872319197460870128386627106203857860537835538505354306494397868041425337011184247212763717930452469985752941551593134874063482062380631288540346300251443730211752348533777837107443936337652475097206912841446401478918868955960598567238405440801388157787593950286738167530820153864394005510939322819439450094638005812513486064570251078735008908714659874368361721728551889268475741718872344600444117521120694814934561199907974327287873184295845665348855818863259763485674762075132793989669653409859734933789132273968751650911197497284652760201485003448957415730498846780475688197499641225458841038254674504371230505426850148131682384108711202367419015399291476260149721751616979091045049599823322270120675014132125658808179242012464520530961902482307065850624518645261456001442241254106027689193657277197591954662683902682109940297480360203585583027993276877340534716063869329684146233022457529194178967463379687691596648664230305001579993230244553236488844720606881317792793513469770187010596576254524298263727503785477875006819184153290021367482765975930365617135867791533819502556646324361869217330945967677755014759865436330045065131941678045084325165690366718120641871830308021001286790284855404267997052748223668192920385062355975571361723934799335181566146713685377411322298182306297681304679320225029154251560314050705271142887321392825386690862798693876722118076365885728693509065868279199929970309364592362167890602949102528810806479818534409868229810207805070777453019356894269387954311451987412920310210332010027957325220649156386797966214269034091487942199964055698662683686748256782549292781196560339578983937858858682260990290536834327775592904417428857498221059763727362183674739031987030241460362694308565388537539944921829205808421341808331393475177940828051069162639563511505311528792035760128035553432819264236286901662224191365090386782644408086255831148969845942392897407299398450451263788486144403547724160960732187799877264137864666148082648628182504954440575750368352271958022428632653904835028177703411764727772128113537450952808240350827659763577354112487602631222371954979351955560813116449556175537576932478859665422418189799828645584161655908760354070562131500288151162493891610194241949598512141541784000667910338017127717234071143784171623108445590561694909685549311545472355573130894576817887312794850933834622575624000)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126832664776050023848539687193761349689590738192260907411399891633950890026037254469825102,69726994908579254037511405876698319746372635080762793315215398390364658741120836466822128414490735184,2285765245981893357756451499482724079264984439537215392364219477083978064986405065867499320112,19489287279121817907780141515614231733010974623222858408444013262033925921183614743434,70000534789107595111427735054523805100371811210592607274778439884268505874423268593986928027916940171,60127387775379220124252410606555345791046778170832418432205824731605710552344472233179632014120884196019873624972,70000534789107595111427728721150073460704532798663759767990587493413259780212387022206899106940564365,8511596058176178471351476382958665658463324028739443765485136430156582943292617619180052923134862,8544987156873485731375454945273165197950399899546671009749958890652620581328636306763300720456591,1039013189845401795368120594956740543991668519977887616544203102297281443898047051011643782032,8511596058176178471351476162021902721163830911443255127359263059700184400572626136535966930809745,69726994908579254037311299052546730789892732217914943783605724489317497173911082192935148251496166291,1039013189845401795368341450839837842032866432165480481358681537784390896267812251786805359508,573444380992369419152815983334578209155295705938334384745186730774266920772106285603830755325694961628053,8511596058176178471351476161994936189666235828633137474756054102002163794131320721350208715338646,37352234708708960213337608215177881635193538541134896106395380618209500698982170480907417090766993593873411751529519933141911,690804753951345287136453417795261447367846056529555498798788207163751002678540421662871262661939269293118120372843416,76562286963456630884397008861310570522213805966878850983465838904533468757884019722182474304260780965,1340496505092867894788485802660563386044441861478636216328986534365888293034986987514769814525,218678370083949468958697818971038888959]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5166081845197634500114574779015658988186621310315866213933525831466860527071632785370338546675075437143184160501578032672396546342295596916322289974920867036225091923485035783836532187011254674141210875985341761772930762828780864587758388308392114451637414109385100745951782573287912092149212500323535499961624410652627284413802828083131196557357462641530340462439325574029361578503009547574690856864285724291475619183310636247849440979668075326804530883137832040583017381989281436608243837890380064801166903656903124473703754881211365781662258571672204554938688136336769462791004328296190570490225766326499152979927156116185261398695760268581197355453392686925521764097655454198664887817058343809724018365338477398640354311097800873939478632299337637111850568170200439590673073922006343919063069533583349668761561479198265610768379326925415575895643760405570640999160972766946309408684486570595878055504517170900219875524137096774692650302851344555071464087148342477719188206554833793532352147048038851403157261514272033897791817462466143562427011755324255618146342324838403455649364714417044878714685869970074471398344046886132297657406950121709194547013648229746460017122728184334155376476180747851638260558300625638279136759674095592710274829871718806032628494282284191216198801680996380073588634805712427530849763493913377548719949738044332302966165283723434689097562514160484787207721321068505382045193386359664659676415078487868630541571007063627039298688679204459178493515073696238112945694740833225073311176347463330237403170778858700472962255835757962347531206427992614893210380701656282831483715044894779105743739720993174313913336104893892175292036665273943135695859965388421711780499635547759889896029510716005598507700307587921793085181330751289591070775323587622732796096209858522410386561343975001616807955776656417744326008752074219987743263350483615273658057418869807158970311861798580137658877660778789840104260815930859918747949193746455400463115394340044915893013503630969446892932194025456664192088674152297144117349579526617009104881461964464195290298778446123702495246115933777125923811024934987589209051181782103447597641860102101494799495191356514923099148766310451001725077439380492002721200962316502933243967785110619414261990501565564924578655857350585284464331852865848936586470375141302106206430190311245274108426584335777672498160183321729373198751706939363511588407568073915204303886827034121070821505843149578378210661240064364930124625754675787832100962535566781670773168652605739051788049197820527724367480796382248915532854584907573945192664225454720816858648749763731671269839313288001855534813870274797668593315061438421672719745923330861936582031065084469463492093854817817536792861511536364605786236952953660428110695123795520303544480141376636448433288358764214417422147528120641537113644110210597233643402829596)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [63885037550862884580599066202769018143225510796905046277203096669577422763372858378721404748800303161458173260953,571203541823825910959784203811191553390151028123393784917987274788911822515346093008369807694567768700060,34400779250852296318503270167590045,38944762048520955777485351886042270,35535793401932841019402456340109759538688784084825303064547225312261969724982473478558547341834925230097653106870942110430370,285804709201802601688288722337874261156,666200294627212588934008497583835492742843786725271629779744952641390240671750698844691696601427150480320942124938407,63887698018222973851256955227150270281480054128840053434565993894302065611124138915366601530134650412216757630121,69726994851541248896458032691795843919696170425218967885496493504505837640066982493438900710964049067,344809043553933224718360903244070505264980487713923009408154175752162282883728120526847433141521591710275246888170899,571203541823825910959784203811191553349707816711597953471846824778281822720570523603620147398604069385620,69726994851541248896458032691795843919696170425218967885496493504505837729209545654362812166273349013,4952060006904763897976054527382,69726994851541248896458032691795843914759254969677486382571764473317068669004921284814220010308351383,69726994851541248896458032691795843914759254969677486382571764470658369258806866924473162666803836312,8511596051213531359430912193822734852875885616415708563802343976173964650376417485055244638467481,143546840409936371068304889566787724836154619787983481849004998389627716726438290904062273240040584602,142453215047544865106118638453228914153478035072536875630792113086422740226838602942450516651529057691,69726994851541248896458032691795843919696170425218967885496493504505837669778752362107641937717736860,571203541823825910959784203811191553349707816711597962460083054061982099380535115843777745129857395832221,1039013189845401777274281273660001813095200880910120674292278317404047210162008946814773999006,69726994851541248896458032691795843914759254969677486382571764472652454671110045496723087221818766751,145734091134719382992677391793905346201507789218876694285430768996037669725637667860447578530309584288,69726994851541248896458032691795843919696170425218967885496493504505837669775122928191530854974076321,69726994851541248896458032691795843919696170425218967885496493504505837709389204185323699651746051490,4679299414620781862582552197621281205040806434502816824458011974787497653393164875412565567461692685294876067,144640465772327877030491140680346535518831204503430088067217883692832693226037979898835821941798057380,69726994851541248896458032691795843914759254969677486382571759028134583936066822132511056433730663845,8511596051213531359430912193822734852875885616415708563802343976173885418585207210413707183109542,126832664776050021639926913288574440075097763782973715123569130542484755609356364498974119,8511596051213531359430912193822734852875885616415708563802343976173934939815474635928647059486120,69726994851541248896458032691795843914759254969677486017196355140591582536713144646096522948443747753,656327998529500117824541037935619980976491101510001531618300882791784400059066432170386889632462921456124236809745834,17756431249282410461685892213808061954448076542970586270875425149797239542262053652408602804204971,69726994851541248896458032691795843919696170425218967885496493504505837729199874247715818742281778604,199442100303348863673235105199159404447730884252837379748529443464252347009933153635775956,199442100303348863672965499147657453564862396177229473477210474794036156971143707083519454,5003631275653182119984651543874506238741448953943444674799481147335961843032869702585278106471708513864786061197016413695]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 98265443058481169859017342402372300105129715465472428560547049685342930607999181627582796004338867239602381837396066904754683006640602236522750682159962106447861011461839910876318157396815501354318433274297860400111689840092545924131136082353910245828930456036102480838080475741557789771305960500648265468319486576434843497429999302583807125809676594673547805411196413069863767170123955379956758096416205248915411446415472112707218603391179427439518378581505324293520069149655495015490758107840485007931443312217092649133669671011131086963424781610611695074641970393005121285101081516362494569134147939354460585558484070437204479342637946674231681273099493293012183041400580664232729858586132851248432668356081004911586305811489387141535973610121782932982616489774664660733739628192563788297283978714775576453431880166215294297928730946699767546705007274058346261232757684919340442758134006260681822680952450518988021242534233969459233283595695247445510973094640757754723525441479907931923636377786180185118775439765101203538860299812017346939859793904847426230894079903253701005781142534618206568647297985332045967225837559883861486511446458798062027592572854458941671683679953789120218665616823888404709836386105832338166778535508234949835028297258525469081198572953960949278427849797383441958232971505206856338187844513701318579760157357021946199166547970149430645684420903177767240595909295626536081655167564269451480721653823011359152835282284222914096330774886945162764461982920320226311751247686464774319687801545797229770073148247865595753743935005414202269311229659344803820949672933184023149561990239068534648680150176665718226659318489051698639015860210904202056976992735499978234504238276178615738573469396441662457372476143352841040351566169757742185287166361598945515527030550910421411008095199370521106747737369893407894839732263307340613665636290508509391077654263819345875966939703843242827652127068259686102715464621536690456828312361623500064545414436280003323613751065443509052802191286403855100707386242590817089274357934145060250719093762267599471971890710476962275492156713697683760580259102054707421119230525693992715530793723300273064873244122249158195127407508797024933803770112531983672796623452266934120339677864741343254589416286413185119680876951632886420546056845974732967057695901236998632983539914974621060245054762852847392753162015523203107505076243591503935046706679835932214116217408211206965253095578184596866800598286576307737673154032674881325271472017268718338633760431137712740359109407679125019038977434095316299155884052040875380304957186363509570724111394392328205782712036970889985241456112899369858268735876878039560517338627791888105329444705121208456409837123631562100730805322602898487057382151175520889479470835421171181793304277953117926288829316710806230391927413642768275449164689532929738144534233406487691276027771918431854712517100794378982966569673930840423602271028289302724552896183047806555797661357758146681772)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [24345959509686140585078796282673028999616991720853207211573544286381186634196635989571,571203541823825910959784203811191553349707816711597968446027894565415420621900618343770466371781789857349,135784726042896173477346177436366336914872496950776871916150054421927931392328881567544939,99639379003567082704651458036363521303041468727147718940309101,82973991663651061780768999976148981978583586302038746059115842036663601579190957719143329529224643562677228124091,16588386674299060867803491598582260574835388972941030101681877345882389256034280768537953745090546,9112358713290827404502315903651306485855572092095980026940294250202710186108591804727315587512312,611520041609449128736218905663172630381599511773315411018681269864512854535405348043709868459071037880319]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 28491707522597387392930119513923642924588513215623841961394829411565298641489414085028293339640921441887204963294863633856010721144044986023064380285342720730185055621972151269311988226073874706168670615669298788218379752108691245831230206054253010466304027499561558361486695031052969694385716161591821368085342311467217201473632219286569132328421786687283030330568369757725800154404100982790759270635019439726007129177474511123956843701481752246322200581229384157418748322013909618054529288301118528807179169424816173518243485327047858086566112798127902708898908263985614613504986606581074335459847608930384751944636068907601237877167978462317659775834902449010296865288099510480404126485648092351085687843190908305998019219091586356686555995504907515556281762088791093730980167386534214968225522753723699907793263562499077486253045919213302485971883960438605640568522279308984419729033218766129009198461490090434215567325913511783836034756930842243815605032260960802407107842203672036760307094159384116026333571800336829201250542684060139523623520832728023505019605545368872916615776273127794793348037544623804036276647606580232164922302403618135295423426620457661562173707338122662735650060761388846482837255591512135177423896671297024368435493028564616695585906848291997205217235243459740000976297466718518390089429835152097820099625721648501950581754590847652307600228714121812097496740952374467189539066502388924144847763062384910754811521507945699629727868256198513549498312506244186139478680324277592053646161273907564834094313030914954528483831737438419136678499160056417833703571192832986607296421250470120451917513660633218586122612817800258455207324316097976142418018032190979516089347377526346060989111919622138393851156358043277320382478908488497906081305388498662954304034201219088750358240634529961417631083635576266394567133155418222239856370211497419658745123038690429872630956978649790853295883733411074179547888718973997395072816236697030731818004418741014254775460786697862469379495681226846076080554285753534655058065694949318013128732737218817067657864311485868836003716783676629456400802990035845948304630385089071613137010697015711865692426143855010485625688765214770781257044391289780370667046906277092427961361362235086860456945734267756686518040389494172865464792019653721618505692703047548930762254051649478678154351027545805081962678110962177585038150055396230532121998667011233905207205954637754783357993467045949333885233809906383696967300533967673223742035760955184047695727416910460385686022044801553333889493121273332345101883981329786801628236727491816912557351841521428399823979955030943904256481450328618266888875360518575096524923514626124427981352288769910838042736837129549448917441252301476161458399589523498232242434981489048230483874119415226935463789114053335974568)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28396621404742838086828668914350108,571203541823825928366522570381767048077190153578998464027195491150250774298178336775799026829722122303588,571203541823825928366522570381767048077190153980831054806558476922676231593206607194101374579240081668199,8511596058176178471333382322741044259339779891840528356233414234974423383166976236436617131309160,8511596051213531618808812134298739698069806411264071787620160915213612578616469496655974687160426,45397310339267269410514539589037481849070466537110088664917431745525633496346951413533052262395234266931269843053,69726994851541248896458032691796019164286020576341251347559483015325370972861331114930337466963572846,69726994851541248896458032691796019164286020576341251347559483015325370972861331852962258591917652079,8511596051213531381666613376275171470596502673257198066788433520639040640648151147927749997475953,8511596051213531374255919665019530157895979483279238694019380881238258424128675048978816438483059,8511596051213531507651120785399777644370234582571159687607705147023916635103849442228937078978676,571203541823825928366522570381767048077190153578973944098541636928517040745743931828861127003767184668789,126832664776050025284102927324993340320181298516563183878391162963536237070041028885592217,2582563900555159835678351853890958245024671683192036364327965590458507994783106878999415594813862481849590154809600751771,69726994908579254037185303688524839422102956001213959913174327260650430953237851716522128868693358750,30506011845625926320829730280683687,8511596051213531359430912193822734852875885616415708563802343976173875515064892927371507990116520,211377857977196408066011852857530009121254016946152304940887064766593009536383253072689492,1039013189845401795367568455248996294478788401192768516553674944705067948621075371365836634454,573444380992426462627966180060990031941452610156562764976114209729191342179536291649856064443946364942679,69726994908583730371649804366796297681933832497863977474397432883670836330659294815069105697541175640,8544987156874335745385584079721857309911987113257726165212114808763644712861722727140957339367770,8544987156874335700921421812632884772091899272629020709703159470192507300362586169528625578228059,8544987156874335678689340679499534397440680387675614643267636505167713315547379199706962451347805,70000534789114558244073496138784427027737992435693043971547128812020660768621583301280494808333400415,8544987156874335700921421812592438267260728869921569549556440697157668121710010468102315557632352,1039013190695371341334987914229808849910780494958469768274265868789218587448268010467209886049,1039013190695371341334988183835860351861621457079258154659899629544124831618835526157917600098,126832664879801548590290427445895422689488691773693764622708851076244124165673294695086438,1039013190695400984109833125501515456088262243852774200913388748988529890544348919644377168231,8544987156874335663866138594287786782362510979745714975540362901414658860385450698202143212550505,1039013190695334286053646884584650985043072572698435103119536827420387608031502316883738212714,3723874771756197647669024045420,39665930599475130757981282063079402019344670690601882944190534886264402053657661529563874870915477035465577654836497911757165,72151907442230605298357261773828463802353476047953973769055729600457376603751349709134649711684917856143721740657,2572472058110489978144162869531698395109375272124272447442780287463500121621009045916559927959473693407080062807082908040,4697656369089690538648545644643316171603048055055517887846400850432130370157027260269293060855151668574140810,1039008714664797204716255979000397373627721777595001153896168124041907943251876117042009913740,126832664776050022412976447060118804747322859809320595658729810729984925044498282670307736,69726994851541248896458032691795843919696170425218967885496493504505837590546960709111142631233141145,8293864439801091012441885100051207093227320300708307890985038779323222913848178990182279299050924966456441251,38483200975584932143333668932720890613829511397900082709689827667936666893369616421260002850982660902479020013990,8000294376115193258429397089440071949370223824723551970639773581475747966813010516974561857759816763983378863,21073691111124301271227428908391783144614488009242312292539899237829480086352895956588544874995890331852340088779264965589424,8511596058176178471333382322673639454752037922406185631807641380525053493316398427238795499911615,94907467385466189405198346671247189969671446088560348359053458596701827527668957785243962358910723516229789369148376126332251840516257331651,38483200975584932443715002458531255885334876556994096629054013407216130032395171577351879275510284840327224342983,8511596058176724861827749540842226608155405734003018564477856215964006477499113408994487893604808,8511596058176178471363235412580625795570556943710525230396593422883130406509869143684644975262185,777481973775803588892829106841607662194868820620268320241892949329480607723190834333117254076591197970963810115630193151011504954031544782141951]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 167731663883234433721767495576784082630430560281101635202672482647800201622862960744131879258753983852674614040176732528653138641852593106096274950317263758023445639980595607537443675551609944083498984542839867992494221493553965379823453021016319831453555604793876592722254202469473762354236234303908408694859073816289199214591791439993201832616946095009736288803817221553411575845661167826112909279150368083096064232919570749878160992732681485949281124678980248095085870178521194924133820110339843674358438811607752816475738938504204509053585217350935962278674317310084142159844159068052410270294357881519413773285310802797356433021060057231710207134987958362483213033339823098923862497595420799192722328700533861488325324956697939248162147475833645662029519198289250489959561570460321642673363464073724566231343477703631540255749416102718053621744470936282309596985898814970435496670911514234855698034956444708921847709264185465236412544598785070393883255093543387412643138619250359169720971225749373539434107050416493773915849542081058368045132340032378531762244953944781449713717923967723688405474385659821836096698336035941829629617439185724667568137186131176868408239592991507417025631883592312334576576822992070449793464709653137541630135506090516569432905870358494042761713374235259141740536319946607560511156904817161258365212435730353485132194114822817325036236930034144950558136020899045401243828984518624627015241064945407642536931658829059880107688766267364764204578536485596313626341932770376071929765347003816747185375980274730630390085233770879289391737291060126364813881663870237228557468604439512003569097703058462029257795627121743990785583862733440649309143114839706223319925288894481169597970426816961614394247457832203185932589824153848732647856486409771396424343932003658851022750318227834551968592951611654808528451407293307143887277050192782329493831883429397908555562756608192692057882004936737617926645290639371130350001306050110036565131151413392232383237726391485888269713975730272082118298355052135240188885432609031382867035353964048288557300866435515652473951728503908578302779437578965057681304569224648867016234804590970029603425120938428311421080298596885424950925773411367546703751328409614098641111904803614793242033714298965819126231608915196133961200952796361027719758200857142197148958668542682807653077388389283999915568282640721426396312460456168281936962212793466533448189955954732008282619857105605322414156850866270510630889845194889416799855725852033535201159555790942235181477874006829156329202705389283485759734233797873599728285057944342793897427227691838493653464750298575094995539134902775412671905142522960206783376357145186932237786027782938154093096619983675602280946336669357352181344042367209727837569597217267006992541279034947360065336442728395871548134226720996471072566213237686591647552453580696502013304535549404091708778929555803568362730386415772507310114489452870029228545047509086499608404885807933126685787425243959919689196238012873875277874054105214028049717195239352154522252927281443124222804534783522518517857356482770070853618432082600)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126832664879801548590263460914397827564772206833869035027452616705830356557356011605834272,1039013190695400984109832667175837284082900812695592983869702714579659386632658837372638706232,72151907442230605298357255804674720775283189924176439373621803447277576562648402145547494140009977263423202900540,591068425766753118604142639551895312591119891858853383121187027234067696426369797589572547081282405574063564785826365,126832664872390854879075224407289284524216180731259756008851620607306842068280647425833537,38483200975584932143333651525071935052588461749958181489713486745731191003942255911882254364134280271089461476014,3268310416200407090720854358823,571203542291081249073654050665391176150840597097365075724560514031334569433221497764520878575583022398258,15482503024420168778543985614919048577299200122337086198384435771415559261200190651220,25802961178855437388268392712790668179598796850142311852512403593685364848100542364504,314022468287942000288055744223337835459515254251823092613680944061913154005680896888387233055157464293307631267855199,837734260569350315997379870965289955861411821127069502610955407399304506894694983177052499776218117290848,80389975731826901752048887758766407911581852470941972747344801826638648251267505341045677912878070625,571203541823825910959784203811191553349707816711769631891847164891045977711081179482421541527627552111459,86951727906175937525166394440119272007641561679922989337646206145421749111826935562747078475140676452,86951727906175937525166394440119272007641561679922989337646206135452295665391928284955081142293347173,4277165383049711945628975663015020813488689806858309178016000088052377244574467334166508793711929711049914909925358812159]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3985695727446968727853815395431848143948611231905238151842645082375464563402236374076690107419827048125086001530883155164696892317744338071540756424708766737322770699524013603325065826798825281590662671238745166881573802472965726404301518650188121512475801708232854324223402167708003434303737324742859720256962058100277073654752580495758607061468248389027038453555259492368923486626965666296218716103294553622835318535285775050366156193936235370288680239314478842091209598746999752085577273363619804849042906049660143520045550532896134112622837135806857298055774361276712802900265432157906806459353338838571823919536030177966534096388312838754088800985903546887261362328885374365340288581003377962540429633679285351467071255980532896216048803107917566345311753766765547655338455186920202251036969523800363318414468075136486988429414175833100876409679247202034724510280409964620827789029074880364006199051066001799066586939845588661940999081838628323683283603283026286253540240935950235531468854915879584782890070413777354260503512184108979000821718856739670199909142469289986919596217219571924730789972386464039645114881175225811007272553894859494658577377703864817794727246480795780952259087116827720362607549718513793603249567766460316461176017420279611047399493126832549119234894097220773867477550156103632838062119297057911073747323290929794827186576453699303340596923999195651015305188324701075678931444685324982040301898110735334916463277892554714436079189494453050757605647897878662134831735260171149689478385370955234867349883974025362279431938338620907175578342752320409988018900895759473831535328906290106202544007183014087488490716127569113028156853348449252312216847292863445746858891980559822321526541504107088436266956413270786468974991172352659434172354268917152108008615772684923086548613738635786534691443435874990060601231403749967437323587837951544538629236757839122477022769530091427450690002647788361436964644640820022175061566360571803917786499233997316647222616259844247636216163070797160397705427340825852137659678051264607241713963068022163824849275709759214397974236470212889792259899622084279615891357562252729019985974062049761296694754747181427649877167841907585597714323592390009286661795843545001041870862078675964694825006000475902471822932035657368015287294704238519002035152681656274607355365896815960400913597356819655448655989326596566396941335980200958960038592261897458432684953467384734438465830062523948478451454646081380340089076005491805119579246814216583314714276841975579192202527098888974202106215115923273585511334170990281442898125546498315461788210927394476165730754121864671370643456691677796031016184224459867293664824167501583812612034238533796489164180174623956413938813530519111583185699720249745494139826767972835111542962054450257113661147943833462638763573629764270396897270354381912479305575167235624879264601882874748187047369960761271057620495283002678884210022965400887018523138275485093519777)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1889953982473165119289262790807700754331018981083835886770026840542310218866998459]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 188 s22 15360 (Replay.Compact.unpack 188 15360 103290942561125377831680560928248713060455037230274165704700608456774200800602648090391569142513582076561953104365241031780696642719878531329412414376583238894477787942964730285116077940017638003064505192081647135833772988025811563973988570738382421340438794309298087293894162420515989501571886804910484291305757876208212476017173612398148426018427532932866640491718142889436755650785003798676578470291296386398733346878529395379229536812006172380775171099128981878619338233314561007650462389985665617303958458708380236718162510066275051321705626007595968522190559588729817236396587201730011990963897242458741129840392571576991765527986034456409805452468114060236102187892737024162137622368170940593682710485953770244047086366934939095121686596218270634689807733681044743495806327780339068063915558116518082729400182678150112209763866082346920419029883239588515390899043174642563626065657744081438532555791392706000129661568094394931270378533897714342322498702490691691503946455084811492395839718920577799044768914666879037610862316368)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496453497234165140492394705034223108447939455306956808 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15547
  rw [show get s23 15547 = 61514547676923695490278496453497234165140492394705034223108447939455306956808 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496453497234165140492394705034223108447939455306956808)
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
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496453497234165140492394705034223108447939455306956808 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496453497234165140492394705034223108447939455306956808 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
