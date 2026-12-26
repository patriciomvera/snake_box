import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4342021) (leaf 4374789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 40134925950983) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40134925950981)) (.fork (leaf 40134926016521) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040142857783157604356) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4325653) (leaf 688339999733882083300511727622)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 4374807)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870927) (.fork (leaf 35736342749201) (leaf 53328528793617)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727649128457) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4292907) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4292909)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 25841409253391) (leaf 34637770711055))) (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 32439284441139)))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 98410250559539) (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 99513654485043) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258023) (leaf 100609005346855))) (.fork (.fork (leaf 65425170161703) (leaf 100609542250535)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136297) (leaf 35737953542185)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119913)) (.fork (leaf 66524816023593) (.fork (leaf 70926620696633) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 782434928916963015502575599644)) (.fork (leaf 4227389) (.fork (leaf 4358461) (leaf 69823350956091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26, 14, 62, 94] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823)) (.fork (leaf 4260159) (.fork (leaf 35738356260897) (leaf 35738222010401)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4243781)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (.fork (leaf 4309319) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 4211023))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62128917192777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 63227757764691)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4276563) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4325717) (leaf 4391253)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 53332287348809)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 66526426865737) (leaf 66526963769417)) (.fork (leaf 70926620958809) (.fork (leaf 51133398212635) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725718556749)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690018337) (leaf 53332555800609)))) (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 61029942616163) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826438324303) (leaf 69826438324271)))) (.fork (.fork (leaf 61030076637231) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 906244043975736062012593651758)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627683438643)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841377) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023611969) (leaf 70926889590881)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (.fork (leaf 83022322917507) (leaf 109411541508227)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 110511187370119)))) (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 980510172086854270676569718796)) (.fork (leaf 4489613) (.fork (leaf 985462537371051437788683649038) (leaf 985462536780692576485103419406)))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))))) (.fork (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 135804115935383)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)) (.fork (leaf 4473241) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 121506840682651)))) (.fork (.fork (leaf 105014166282395) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 105015642808487) (leaf 4555175)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 105015105904687)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 133602945179827) (leaf 133602810945587)))) (.fork (.fork (leaf 101717107974323) (leaf 99517816152213)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4473269)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 106115691389111) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (.fork (leaf 136901614280857) (leaf 138001528610971)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 119311307448517) (leaf 118211393167559)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 122609976598727)) (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 128106595131529)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 1134023806189564056888371396682) (leaf 4489675)))) (.fork (.fork (leaf 131405666967695) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 132505178595529)) (.fork (leaf 1148876064014398190837610709072) (leaf 4506065))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4587987) (leaf 134704470319253)) (.fork (leaf 121510330671253) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 4473301) (.fork (leaf 118211661586583) (leaf 1163737994057486516208356474966)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 139103053717661) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4489695)) (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)) (.fork (leaf 4588005) (.fork (leaf 131407143526599) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136905372803241)) (.fork (leaf 138004750229731) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419347153) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 134706483716275) (.fork (leaf 139104664576213) (leaf 134706483601589)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461525)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4473333) (leaf 135805995245751)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 4497955))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 141304224768221)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224686273)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 138000722780211) (.fork (leaf 138000856997941) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12885426211) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 548899) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 138550143057966) (leaf 100067638165556)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 42 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 138550679928886)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 138552693194836)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2465803)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2727947) (leaf 2744331))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3137547) (leaf 3350539)))) (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 4071435) (leaf 4071563)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 62 0 (by decide)),(endpointC h 4 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 22348431376) (leaf 22482649104)) (.fork (leaf 23690608656) (.fork (leaf 25301221392) (leaf 25569656848))))) (.fork (.fork (.fork (leaf 25703874576) (leaf 27448705040)) (.fork (leaf 28790882320) (.fork (leaf 28925100048) (leaf 29327753232)))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 31609454608) (leaf 33354285072)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 21 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 2793619)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2547747))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3137571) (leaf 3350563)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169763) (.fork (leaf 18322145326) (leaf 19932758062)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 62 0 (by decide)),(endpointC h 16 0 11 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 61 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 23690854446) (.fork (leaf 25569902638) (leaf 25704120366)))) (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22348726324) (.fork (leaf 22482944052) (leaf 23690903604)))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 27448999988) (.fork (leaf 28925394996) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 31072878644)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 20335476790)))) (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 22348742710) (.fork (leaf 22482960438) (leaf 23690919990))))) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 25704185910) (.fork (leaf 27449016374) (leaf 30133370934)))) (.fork (.fork (leaf 30670241846) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 18322292800) (leaf 20201340992)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 62 0 (by decide)),⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 20872429632) (.fork (leaf 21543518272) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 23019913280)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 25704267840) (leaf 26241138752)) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 31609847872)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 26 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 2 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3350595)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 20872495176)))) (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384))))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 33354743880)))) (.fork (.fork (leaf 34160050248) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22348939342)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 25570164814) (leaf 25704382542))) (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 31609962574))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 30133616724) (leaf 33354842196)))) (.fork (.fork (leaf 18322473046) (leaf 30133633110)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22349316220)))) (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 27449589884))))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 33355169916) (.fork (leaf 46574649350) (leaf 7586487)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩,⟨(endpointC h 61 0 26 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(missingC h 2 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 7881631) (leaf 46843117578)) (.fork (leaf 67116753595) (leaf 46977351692))) (.fork (.fork (leaf 69667201725) (leaf 8799247)) (.fork (leaf 9094195) (.fork (leaf 47380054034) (leaf 77050077891))))) (.fork (.fork (.fork (leaf 47514288148) (leaf 79600526021)) (.fork (leaf 10011811) (.fork (leaf 10306759) (leaf 10601707)))) (.fork (.fork (leaf 10896655) (leaf 48185458718)) (.fork (leaf 91815830223) (.fork (leaf 11502937) (leaf 48453926946)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),(missingC h 4 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),(missingC h 5 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),(missingC h 14 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96782492371) (leaf 48588161060)) (.fork (leaf 99332940501) (.fork (leaf 12420553) (leaf 12715501)))) (.fork (.fork (leaf 13010449) (leaf 13305397)) (.fork (leaf 13600345) (.fork (leaf 49393565744) (leaf 113964458721))))) (.fork (.fork (.fork (leaf 14206627) (leaf 14501575)) (.fork (leaf 14796523) (.fork (leaf 49930502200) (leaf 123763548905)))) (.fork (.fork (leaf 50064736314) (leaf 126313997035)) (.fork (leaf 50198970428) (.fork (leaf 128864445165) (leaf 16025473)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(missingC h 17 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide)),⟨(missingC h 23 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),⟨(missingC h 27 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide))⟩⟩⟩,⟨⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide))⟩,⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 136247321331) (.fork (leaf 16926703) (leaf 50870140998)))) (.fork (.fork (leaf 141213983479) (leaf 17532985)) (.fork (leaf 51138609226) (.fork (leaf 146180645627) (leaf 18139267))))) (.fork (.fork (.fork (leaf 18434215) (leaf 18729163)) (.fork (leaf 19024111) (.fork (leaf 19319059) (leaf 19614007)))) (.fork (.fork (leaf 19908955) (leaf 20203903)) (.fork (leaf 20498851) (.fork (leaf 52480950366) (leaf 170477019919)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide)),(missingC h 32 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide)),(missingC h 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide) (by decide))⟩,⟨(missingC h 36 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 15 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 15 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide)),⟨(missingC h 46 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21105133) (leaf 21400081)) (.fork (leaf 21695029) (.fork (leaf 21989977) (leaf 22284925)))) (.fork (.fork (leaf 53286355050) (leaf 185108538139)) (.fork (leaf 22891207) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 23776051) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 61 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 40134925950983) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40134925950981)) (.fork (leaf 40134926016521) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 18143082831881)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040142857783157604356) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4325653) (leaf 688339999733882083300511727622)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 4374807)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870927) (.fork (leaf 35736342749201) (leaf 53328528793617)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727649128457) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4292907) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4292909))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 25841409253391) (leaf 34637770711055))) (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 32439284441139)))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 98410250559539) (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 99513654485043) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258023) (leaf 100609005346855))) (.fork (.fork (leaf 65425170161703) (leaf 100609542250535)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136297) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119913)) (.fork (leaf 66524816023593) (.fork (leaf 70926620696633) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 782434928916963015502575599644)) (.fork (leaf 4227389) (.fork (leaf 4358461) (leaf 69823350956091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823)) (.fork (leaf 4260159) (.fork (leaf 35738356260897) (leaf 35738222010401)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (.fork (leaf 4309319) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 4211023))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 63227757764691)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4276563) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4325717) (leaf 4391253)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 53332287348809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882121)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 66526426865737) (leaf 66526963769417)) (.fork (leaf 70926620958809) (.fork (leaf 51133398212635) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725718556749)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690018337) (leaf 53332555800609)))) (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 61029942616163) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826438324303) (leaf 69826438324271)))) (.fork (.fork (leaf 61030076637231) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 906244043975736062012593651758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627683438643)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 70927023808631)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841377) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023611969) (leaf 70926889590881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (.fork (leaf 83022322917507) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 110511187370119)))) (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 980510172086854270676569718796)) (.fork (leaf 4489613) (.fork (leaf 985462537371051437788683649038) (leaf 985462536780692576485103419406)))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 85222151577731) (leaf 85222285795459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))))) (.fork (.fork (.fork (leaf 119311307055253) (leaf 134704470073493)) (.fork (leaf 4522389) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 135804115935383)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)) (.fork (leaf 4473241) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 121506840682651)))) (.fork (.fork (leaf 105014166282395) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 105015642808487) (leaf 4555175)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 130303739076653) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 105015105904687)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 133602945179827) (leaf 133602810945587)))) (.fork (.fork (leaf 101717107974323) (leaf 99517816152213)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4473269)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 106115691389111) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (.fork (leaf 136901614280857) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 119311307448517) (leaf 118211393167559)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 114912858284231)))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 122609976598727)) (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 128106595131529)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 1134023806189564056888371396682) (leaf 4489675)))) (.fork (.fork (leaf 131405666967695) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 132505178595529)) (.fork (leaf 1148876064014398190837610709072) (leaf 4506065))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4587987) (leaf 134704470319253)) (.fork (leaf 121510330671253) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 4473301) (.fork (leaf 118211661586583) (leaf 1163737994057486516208356474966)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 1163737994057491022557568614486) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 139103053717661) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4489695)) (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)) (.fork (leaf 4588005) (.fork (leaf 131407143526599) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136905372803241)) (.fork (leaf 138004750229731) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419347153) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 134706483716275) (.fork (leaf 139104664576213) (leaf 134706483601589))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461525)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4473333) (leaf 135805995245751)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 4497955))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 141304224768221)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224686273)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 138000722780211) (.fork (leaf 138000856997941) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))))) (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12885426211) (leaf 12886237248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548899) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 138550143057966) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 138550679928886)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 138552693194836)))))) (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2465803)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2727947) (leaf 2744331))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3137547) (leaf 3350539)))) (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 4071435) (leaf 4071563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 22348431376) (leaf 22482649104)) (.fork (leaf 23690608656) (.fork (leaf 25301221392) (leaf 25569656848))))) (.fork (.fork (.fork (leaf 25703874576) (leaf 27448705040)) (.fork (leaf 28790882320) (.fork (leaf 28925100048) (leaf 29327753232)))) (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 31609454608) (leaf 33354285072)))))) (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 2793619)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2547747))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3137571) (leaf 3350563)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169763) (.fork (leaf 18322145326) (leaf 19932758062)))))) (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 23690854446) (.fork (leaf 25569902638) (leaf 25704120366)))) (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22348726324) (.fork (leaf 22482944052) (leaf 23690903604)))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 27448999988) (.fork (leaf 28925394996) (leaf 30133354548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 31072878644)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 20335476790)))) (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 22348742710) (.fork (leaf 22482960438) (leaf 23690919990))))) (.fork (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 25704185910) (.fork (leaf 27449016374) (leaf 30133370934)))) (.fork (.fork (leaf 30670241846) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 18322292800) (leaf 20201340992)))))) (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 20872429632) (.fork (leaf 21543518272) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 23019913280)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 25704267840) (leaf 26241138752)) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 31609847872))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3350595)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 4071491) (leaf 4071619)))))) (.fork (.fork (.fork (.fork (leaf 4169795) (leaf 18322358344)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 20872495176)))) (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 25704333384))))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 33354743880)))) (.fork (.fork (leaf 34160050248) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22348939342))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 25570164814) (leaf 25704382542))) (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 31609962574))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 30133616724) (leaf 33354842196)))) (.fork (.fork (leaf 18322473046) (leaf 30133633110)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300)))))) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22349316220)))) (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 27449589884))))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 31073468540) (leaf 31610339452)) (.fork (leaf 33355169916) (.fork (leaf 46574649350) (leaf 7586487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7881631) (leaf 46843117578)) (.fork (leaf 67116753595) (leaf 46977351692))) (.fork (.fork (leaf 69667201725) (leaf 8799247)) (.fork (leaf 9094195) (.fork (leaf 47380054034) (leaf 77050077891))))) (.fork (.fork (.fork (leaf 47514288148) (leaf 79600526021)) (.fork (leaf 10011811) (.fork (leaf 10306759) (leaf 10601707)))) (.fork (.fork (leaf 10896655) (leaf 48185458718)) (.fork (leaf 91815830223) (.fork (leaf 11502937) (leaf 48453926946)))))) (.fork (.fork (.fork (.fork (leaf 96782492371) (leaf 48588161060)) (.fork (leaf 99332940501) (.fork (leaf 12420553) (leaf 12715501)))) (.fork (.fork (leaf 13010449) (leaf 13305397)) (.fork (leaf 13600345) (.fork (leaf 49393565744) (leaf 113964458721))))) (.fork (.fork (.fork (leaf 14206627) (leaf 14501575)) (.fork (leaf 14796523) (.fork (leaf 49930502200) (leaf 123763548905)))) (.fork (.fork (leaf 50064736314) (leaf 126313997035)) (.fork (leaf 50198970428) (.fork (leaf 128864445165) (leaf 16025473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 136247321331) (.fork (leaf 16926703) (leaf 50870140998)))) (.fork (.fork (leaf 141213983479) (leaf 17532985)) (.fork (leaf 51138609226) (.fork (leaf 146180645627) (leaf 18139267))))) (.fork (.fork (.fork (leaf 18434215) (leaf 18729163)) (.fork (leaf 19024111) (.fork (leaf 19319059) (leaf 19614007)))) (.fork (.fork (leaf 19908955) (leaf 20203903)) (.fork (leaf 20498851) (.fork (leaf 52480950366) (leaf 170477019919)))))) (.fork (.fork (.fork (.fork (leaf 21105133) (leaf 21400081)) (.fork (leaf 21695029) (.fork (leaf 21989977) (leaf 22284925)))) (.fork (.fork (leaf 53286355050) (leaf 185108538139)) (.fork (leaf 22891207) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 23776051) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,1862084285640941804983915515912,249914984625692740376979467474434691081,249914984625695158228834904699001540628,15659842670925289361162544214577174,26611551472501694385986224773140505,170161711646017024453073155569078505498,233962301555048275485408928096351457310,43974660955555465882030788471492640,817949478945,180786690887054981592196098807461842978,2795589178279578608743152335584827031729545696354209435686,43567507215594198805125342282715176,42512821916204311943080085215842345,180786690887057399296261342489443831851,252573765106100831984798803976665862191,24907690380234662015093871099580467,17525962981982469060043605337935928,4536095224758256227553485590585,32886730854116157514563312765433374896712696565821,36348583891762914624401709066096704,25151990491887668129870123727786051,329669314529127012267222960764056244292,170160738040838447749610000645591928901,40161567950068951842328705229721672,249914984625695158228618696732784169049,14929438218943998222206473618591836,227315350190570389196951915106518372447,22068687851214777970012097658523747,204715716399240931661029344854877540453,43567269502090665129625028923592808,206045106198743160584691743550461382762,252573765581478272060221599536183152748,17525824332698954829484502415052912,196739373710084838569004015051107209329,180786691055414826934773596026428461170,3169205089899514502266808701045,140940972151,41216362200273177183272971102195834,337644682622678749505226878858565652605,271179793743935201530920368754601496702,233962301564954217193286210091148644479,42269670743487100654289191162679425,2951377208353343733151826251906,149531234435,129667010692,146314006661,139865002118,212692057483959033993285391561339703431,212692057414605377573633345066795798664,129667797130,142013272203,142011240588,3288099320137791868688260272269,329669314647975301553575518833496035470,3288099321908733349556975440015,3723878398533872701730916634770,30506011848043778176203174583111828,3268289863133344097525284802709,26854801702185222375792807223038103,233962301564917945434128989302559871128,303083537579696611855188474320744878233,249914984615784383621548223609961156845,249914984615784381850534671952799076605,212692057929625910616795628322530791760,233962301564951795799709967101868380498,233962301564954213651349200758264303955,6154882267793533346930356730734165266135311712500276597078,2206991148294064896001969964121238533673771585601999573335,49820572434741449398085698514420251108270520979293128180371801,162180745131974368052331511499049046367,1001911597385824040429772294869718268285281,206045106109543777467506054760994902372,233962301564917944548541147580503953765,249914984595977343288003923809345999207,212692057335377215059369014069516308841,1350338140017779477581043882861119606657389,15578346547842042849527968889311600,165506492359890258497954821390147686776,19229546761166655046053559698624890,1312286337565836058281782451648879284326787,1644360053834124851057981014944967000494468,35537218124943994551041024373494158,196739374185455023761037313553412002193,3249042210005419360038639246116361284792677157527733805490242904134082,24016036828635119678110564402598340,368636613276812330659466685465913164740308923667337255694541525464,252573765135816229811716179195665977830,88066045144415623071326459817104640004482999423469,1111009639630261852526449138356635933009359925617461001923658231255138169659521108321271751868897657885183]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 24524066157999584810644819187647624730045612612584794435652028660545365237815564148438686859165573809741609105633668962106431538178171204270974076755476962670768592069180666514556017076747791473520940984426778331159247514286582636977773231504387216310173386578169352380680905188025094005396181102288355284408346584623512505838731442983563577287730572231482082074548352446787252217798904790869635450096028925022889392108326917894761749994593804934555380878080421104539974161713645803463478999126279992966444013858666300287778551768551687188668818329813752817024522290409975156898428621237934704059776399840208224068327360757434631882475197838943687918646715158251578227046372302306411305466149108093845926781145930110197014745102362894614811967880420550790374782162158062576162566135387311066884106662739260571682070162888593700866424791896162870587048688249080127991548306490569462850745467053620718159161319184761635467927366180907395583718966856180094447718168846671475235591960269185669858100017427971282042981717445691497393998244078279473395308036535505014395370130995111432105920747476095763581956578072103579181600573957272873728713543790614142067918428555145412222457796706644249037642323611410893718748306298687795338181064085046757704562353999568855751130718639729496185247245360690749319616302354683984906903110588602459919312409264356121916699497126104359201861320581884943759201049367995354638183227674263382252162845409979564951589994155484933757152950363700593692885301126374847773600928502893572399211408389038095589204846055859171744890887068853900137458653296431106789109887749798129801927422243900599982026796742016668035736644063205578960334246894129857061068715509128980119532671623832472560656449184625761678333218164159463378302256648642851501204742964465457294821688777940642242130957584338352143587986562575163925789109373328428573929356433618574740055163453971115105499140758253557900103013872462790638656916284540502071354996947112633114269112331038812591774338673550277175163182864143931582203683047333585705916387178223229385935464415552737030672780507276628842485760832929676107158048186581063382601960264066416892934648516293447259417747707015459306683882201205536379579377092509573123032540176782536682242480278527169406382416656081029889698558086381432174232187416671114810375890802084190882847531631857425077789231773401527414394589871851812163585082580999392017183264125297765791581351375466760801777627255903486325863051588280442788401551935233114632030142406443138093520202700039736965573427782280938580624256458448580555543348414603923270906073790700483905291344981019161270799435336149435348588325616310943261575431645500741935282663218651613559762182040413173711148706550967269231298143270408943757906666712588740621601400016545299056586745861860831444570212290850201347140230493022739662701780874637107648204278464098752799774404130588982438502060642906696935358114126453660598096572646383110532212457433047962766335842498233519162717736727645457003436388814010930282634477708076442808357384067446166441375606602897763590836216042029076173516380301181631458186014408323658526922004680164582280701192058127894660505627483924461957478420336275755006)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [27304442171710372516386,3424309838326032246221000471078918795186846298717400512857955531231997,209004190203027195483829063202642501465242642108880671530757198648,26936109646286007343011323707790137,43162096766047774152942870219264826,28051946195562035346909658888251876887217015958751465558761849781868041047,107014781143756877376231532551246975843,28051946195558017560434307140094192144169038765729370387746258747438928806,24990355211791360284353322327610279,2436499344496882689379034403754,751328401830199965595201289394025873053751355124290475,206045106198743160141951853787515392940,43242750948432238402841872903017390,180786690857339584946068513693184037807,253903155380969617994779996593158067121,28051946195558017683039938912458139440126586837514762692312952925762360304,15421720511881383154260358748559852239199505821785234699757142126019350780557214356479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 87535955152506370065748097155428615433193187830657231159772776608690299934337450997163984574033298824385156365304592234804746204799642227497743563872884057239573381503018228049363278544831630844261550392112210670566489479614804155741227643587396822696610678533295727055362214364332080242371164658498466720992188333472704956157493063973375526020679030737366971014745792247463472303563096728802037848186728853514703778124490789243148964422498634203475605485664164244633686184464371708907752630908074821425554234360306040721902514737095147691728129978961940157850147933320266299337978267838110642323870307123775099646007866339549663650440757909852858863341781156744904075914073021760419671109355523278614274782594917441639430030102772036762658051209327984819820294537835662416256277908419415467754478978509511442380378468231415543388563698642961872963091967640615979800738272076215011921166755566282878760338224934748302804352115093167841550478123723019577403170415735123152802268238675670015989525791308213394181432046235038854311576811109378290410414086836761073822590719111486432368969353079042625944889415287863531589283726052842431966107893107448817130543657664096688429829915915495113501106045404652805179234654524112954650045942934394926902410092812068286597851946120676793857835856068335078531633750164542384433240350472779489891951758521279138992320179990087719207159881559439176667922812512635137093571998969103115146799738895458458457028986486789466880556282685283249098807814798170654296141669193413440206084947289956818679910833568638084473246189524750500252931759386538940433306640563141218740579445040472963131784420831876050245522939564164064118645384199063004142777578194867366539687497615104082685857403074175351851250080781007208915234722623295733882238014590841106487382337439912575642141755208796046781794119156316971152658335097215199411702982571988134414544005171748733229211481904304613047082694789574944719321897480529143331333512942030463409282373670774228151047148343936567950368504757609928590308148091166665111524682680735915233394412238370187858604566568665894364128517321746064669172959518834571050535972158464696144144745190744309355430967894967993739481871186893461136116221078806516983536765528652145018083893621125075683096840230986221489634357715866341629539568836240290366297585474710597394479124211567680780660338825148972988243895648808615023492084931852932240545479654952892099720796119457390763754333408748512425716280071343840959897890608897651222489377690615703482222598849716156574410175666306785504614074798937933362577147279181751833234973899036101875811943015177011277643135981101931962500301759896917609001615523571218383931287207270952300562074256835243626312838414305726655662750492604833711105959648745365306074107555179512018192111239694099842599830252458975448791067164720269975717762658536721467509733591716)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [271179793743935201531046476141237638204,3723878398533908730527130326084,2911758290802637286683556648009,25962752089563983969351706162402380,4660951429794490644765523478675501006801967959336639025679988495341105135070489757325672972521953094437442638,271179956122054270383555546618413192271,271179956122054274810828167504234026064,4912455596463784758257670165586,25962682735907564155164629111149652,4437082994599965164110731023445,2221506200552036980309000792616955120718934,289791500822561956476607493682885170263,311059148824479106845913790120268010584,34887794776707811614253449079100506,25962752089563983807211123655054428,22068687848796335998934887491474526,41657524977320113908159717963498964063937754141794,42594189297145527381072347183256681,35374632025900666463176820036080747,4575714140242945341170752361591,4912455596463820795857493038200,2269384412978260889147696247267588540662858264374456542997794484898489369240421270855304877181,2595390792453433701555625211451462813083568142600309537178221082863334780599667720188522097192037366094265130257133701758557744796802,200727545010123037155373195676716569731,206045106198739534249954757431967028357,2753282619418823563321563878534,372204367044940739490769006057225262219,38133366589275718217158620500137103,312791456391268757689366707698082582140321772571067219264882195189915578746791871661058358532532936256971399655855248,2733473160643470340087429076113,180789044280418483373714350468254405781,218009618434841479800169116966624728215,2236791837356909111767401116253038490086034770075801562987616237708819268444207883556370519193,233962301564954213651421278145123488923,30506011848043777671793419247850652,26611551472501694331934218119287965,35537218114064400044272287634625694,200727545178486508832921899181491557536,2674044785497858175912212894881,253903155380969617994779963607809234082,24502874109260193320881697697502372,1644360053834124834132871930343378427253927,30506011845625926320801133582652588,24015571422417713554258430401975471,26936099741556029352577140663915699,30506011848043777960030392468935863,380176407275923842260080016913644009504578146004178104,180786690887057403723516010550748517561,2220495549546233223079903996600685530577049214249770148971888932143390036118139664529212839099,30506011848043778158188776342066366,25962752096817538833002882751960257,2115496342394055,297997407433,347394381003,435988894927,484851291344,604051182805,623380894934,652375463127,671705175256,720566392026,759762752732,779092464861,798422176990,6621326672270559,42837340469862738669863241236419814,5189572799381311270169442850024,41864755433672380431146198277952745,43162829648306087338278822360257770,43486615319706200879726026239841516,44461062357962256359289765327410417,2232717765404240139597514670731141799543358024611765766475705774839516323916719684766313223410,2249014053214916028287662236238416824831769771761093256480794898434351374314826378415780402419,45434994447018386152554990564087029,37906760733334639862,39239988951831090423,49689615529409844472,138791064825,138790802682,138791982331,138792113404,138793686269,41944676733798531495709248820712702,41944914447302065171209562179835135,139867362560,139865527553,139865789698,139866051843,42269195287456958222492404841288964,42269433000960491897992718200411397,145236661510,2204199261735557334387105985238488439509211275777146582977437990519149167647994496257436161287,2204199261735557334389756431093410505288637467100442658966799808548554985720032970879745660168,2220495549546233223077253550745763464797623022926474072982527114113984218046101189906903340297,44218049870799285927118155486926090,1255007116998648201488962828,47059113121571345678,140938351887,140939400464,140939728145,42593713841115384949275560861865234,142011307283,142012093716,142013076757,142013142294,142013207831,42918232394773811676058716882441496,143087670554,143086884123,143085049116,143084983582,143086753055,143087015200,43242988661935772078342186262140193,144159970594,144158790947,144158987557,144159577382,144160363816,147384472873,147385390378,147386438955,147386045740,147387487533,147386373423,148461098289,148460049715,2253088125167585000457548681760313515374446517225129052992705361303654318842314577205837698356,150607009078,2285680700788936777837843812774863565951270011523784033002883608493324419638527964504772056375,2285680700788936777840494258629785631730696202847080108992245426522730237710566439127081555256,589892807300152209935418915857301815609535281823313017336006452769533239056524551505122617,27313001374957049146,36573532514838189371,43243404621879115461828206064211260,43567923175537542188611362084787517,42837994143311386508185462827783486,43162037289307330768059620097660223,42513000181990477314493308056507712,8762595218031459531729805416699201,8762595218031459531729811590747458,43567685481380364176538565123380547,127614650230198544068040666104337929540,45191149885203199064922868645238085,44136484395272087592125245222491462,44542132587345121000604190248211783,44866651141003547727387346268788040,131609150117448007902241212715644425545,156864157617870763629943417648714356042,45435014256477161523720047385777483,44542588233916488025066368329192780,24646544938501084493,25979773156997535054,30592101293974099279,2275465061998144410688951633,34591785949463450962,25963197756440607443559670334100819,40242836246231619887554211526120788,1646051404219908146751539663940108591825985025498520986189550255420785176269723552290655966549,26936753373896771997326899487872342,15553690544417930014907039593976227141012921447475598830934518121880275490428827071026506515617112,5031294213900534324130001360217,30830976061325863755319075576124762,2931508511770125558515583161691,3169281252668908119266956416348,3169281252668872081673844430173,4437086614293784211702045218142,4437010451524426632295009490271,4437086614293820249297304687968,30830500683885788332523516058834273,3723878398533908730527935632738,3723878398533872701730916668771,3723878398533908756916214699364,4952064843050818288247934424421,3723869935610413541557664486758,3763492480381300689683561190759,3723878398533908756920510715240,4417277155518394959670354580841,2674044787859293618926168249706,3624823851102008771389601289579,4516285764802221305012859180396,4516285765982939033117443495277,4516285765982939033116906624366,4912455596463784758257938601327,3941850149484205751154734601584,3941850147122770305940413683057,3307908780684068547398021354866,3307908778618033211142551573875,3307908780684086572792720856436,3723878398533908756920509666677,2931567749578026538715247285622,2931509719957967308410813945207,3248480404358026903089242707320,3248480404358026903088705836409,216680227991626146631373964474400740730,3347527697054273456135469602171,5031297842006212819711761978748,3882421773157893877671758271869,4516285765982812925730270483838,4575694797429831507103957063040,4516266421989107470946063881601,215350837716757361801984392577199216002,3288099321908733349558586054019,3288099321908679299764377228676,4575714142308998702820921644421,4912455596463820795851050587527,4912437462133768681051288769928,4892646137688395506226247964041,4734189810446059357422129976714,4595504256057592763350442841483,2733473164185245202239662986637,4437086614293820240499064182158,4437086614293820249297305212303,4437086614293820249295157204368,3149396840492666722633322010001,3169281252668908119269104424338,3307908780684086572791647114643,3307908780684086572792722691476,2931567749577900431328611145109,2931567749578026538715785074070,2931567749578026538715784156567,2931567748397308810611199841688,3248480404358026903089244673433,3248480404357900795702069695898,28559851264043388645279596993844636,24014927634359034497631122274653597,28559851265248772635984480359683486,36348613544294680262278551577204127,25962722379003041012127721604519328,41216391921713714539212265485669793,24015403004544226530929624579446178,26936278003712760627722096963098019,30506011848043778176238358955201956,36997502145959059064354061806736805,30506001937269170889557269914817958,30507200268063640538086415674381735,30506001937267399876005612752737704,25962752096817538851015082238055849,233962301555043439782256570371100022186,28559851265248772581947881634043307,59459674890208201036099136939375703364598566099826459122177452,568963797548931962870960009435948475645882647181205092011065981574347849775992132723612054933966965970350,4549711394572603867728902718383357571207632304,26611551472501989533895802172478897,999812544253998590460794385441513639343217746919921074,35374939035030261663501614721930676,26936753373896771997313703469290934,233962301564954213651403246153889748408,354244615838900883189965544579389298106,2896650335649181557428597256690425469670843,24015403025096113002293316307948990,37484250253796350409202527268967871,307071221468014946372232190763217655232,34238985495089327314007140776121793,285803330275256584802972368094839117252,36347989610424589072672802137445829,252563705030931376126233574522846287303,345595066740414468456295779262844568961350182687868191479559995765625714972105,16513752838714376899926857616349705705865560232220982001685544068067557850931309680080,7239232804119049745371730425634590856876680098575943128531986326590937,354247131342993247830427383323773179355,30506011840787714159041206554367453,36997412993724048735567014506141151,36997244631460116396829827500611040,5531221893601067047596593882825090231511881186,3479275619725248328983523385117586881175983588,40242836246231324307301269732038117,253903155390880393487528392234463106534,163707363415856724000925370810305104239307542402537,212690516020836410021178806148493481450,212690516020761455292052988652118087147,353584951541336113086410922290035365357,26611719851689850257485671195481582,2232717765525731067678034039509028352966848699567083642912505649745455620978922245371055576559,3746884554131760994724474461358798584930211313,25962752094399687247816819930994162,233962301564954213651421260552936101363,233962301564954213651421258353375974900,34887626399937359663845067264857593,110356576607101798487359663146507944383646524544507,312791456391266516030780145708736590694226106540239422935234852460791403026319657501456049415927765569816823602091518,233962301564946960096539627965333378559]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 62867705339522273533516214657391757663897481426144642293010798688197084204600390506623434213806828329017622740093698131363925495885057957526637270163296057347601215613466445536171038144178560235413940199152239800611857188365666881991849521617188707636977718190666710537049725942463065512590544133996447737760766216833285198469036091256400940494476507764892860569052329084138981644500201450534910395293457917348022071009991585464127041326839748256221989837567836611077134697322568435265298149276195665319874800203994095676165780368879913265117029986067837245070222329126559080910798628458647445471519414086520462659527227895414304029700726431750945873338076506852801244404135246794685465183452939715468499363958121530857485393154137317020445832238144922123689749592537873104033161254176595133959414155716325081941656226738720505217600039990811098546417319790332472897855365243036149810573866641175917957240362912040865444587936687179852326189540740270165308740198857811140903861989616214291732799368409927899811637890143719485398988754052457945185739912936506122574052846135714699940816633345770983554667871547865986212323625395590014378608546051420633890642572778753390784324698618129356138169325618341978153420834413139778683526590234620971315174882128502949955678799450589973088139316252877636121030206455123812854464617881681179681856784960580711619082138771126786225697745328183587845030774419276243039345626169004991299535846308732029176922093279831430777104203660261504398441441066242498092686966899048107881412604128697274339635318069547291687416560534181534132523145994508521037468164422946729123400538514227888343251345731718640094964246946605286334502731850941055005642719536880916111220772840662800052624518857144927020912834199454402480826577037270160378948171797341537272791123440544887820048076356564288436481739694307880632140030654809036457874247715174491278124295231607099688194796581440546589463395008511236931812496743669489237011827971292961230302560766580939598933250374931265372096833731895686114370716455326926488947997204093221095341315877006822099200688350485125158244925741007623050850081997306609786664776810451292475473028620007560380328679443938779530915365675989262697209924930261467583255863330830423270992132606222092295598732291516824007248158176452357508676838169462841923662053773402356646564764053370914879538759403975420194968703710186734046766223892928963384548382966156378780795077698612813178581660807375762633905418462925768538270622169138690474786990791979940526411134424317944986053557178928505304039316309045473313998255241494828355705223010327235976871956570078379755702074322786758090506978039389468059358272997743945742241448978756448927598915824529846404831929564930070962451788162701754564339726505554852643761609889058644846535444463348177374585340311919885808699110398778382703741269283941420444123285284476033494895726985748060192671235283133009869611715473294495125976509737602618145248989657329904826587957585689859384376172193742422877500654427535541746276156878894716857238442336407899130687395968705762172276938213249548198973503434487407839686243765385753343346144659038440750242709373937737466614346226996003620415826241576255654644066284078595706325261062157073190855606085539821146072539741824524828740163210495423315136620196012647705812022876060985008315549570417192328379123823937830072451836983697375767994085043201914974803561302786662296985643164390432229230267579870488820645191024647838748095726240532869014422935904775221462097327182714387487245458054920262884843785602344395859879522561884323909418409040755905493111675836119730175021770367603722703439549036618106399388720387015975042406936396469663834852210804078823221947682346538974408705864732178406064822484326237633580069912141080454797765050185120053151147179419952363166356928415019930262157590166997404240769983836829013685353473686925344971697897556496599528932667626837586939925239436895999996805949331511443345928453101145302940693111458607902072644064278487257910032731491409824550950380813402603449630476429594957381326640039379952266927062253921615078281704216267112904917204629528163051001602378810677298483609509002352086776596232451427170843753870131664)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233962301564954217193286221088143971840,204715715834671364975177894640386446851,233962301564917945138872997732151694857,25962752096817538851017283140589066,28559851265248772599960081387230732,30994037667177169042873213675050510,24015403015424558907461287151801871,26286993318060046824709804441835025,3288235932887533044088539846162,24015403003335005581424214561461780,18457297921372856360828848446971735521944989894416399578264455053476701310314562206468839444321813,4516285765982812925714162161174,174443973988401363246565036099699655027577094983116954663274223136,3288099320875715681430851163681,43486476661956663344217073532376610,24989711445502495691966087917868579,233962301564951795799709984695933474340,233962301564954213651331188558778078757,10544832519685995402344480995411874415589267173789083833894,353595011675925481313622101479824365102,2931567749430452586125570872882,24015571422418008684149211246237238,30506011845625926320820933382346296,4437086614293784211702042039865,36997412993724048735567014504175164,233962301564946960096377471987784619582,233962301564917944548577176378059789887,1677031148742631301095789977472634523883076,36348613544294532688325962169226822,2931567749430542671314674816583,2931567750906282192812317611593,180786690857339584945564070951157765706,22068687851214777970012093631698507,348928272010818129802198241841128773197,116932263533857540553692416912386727294233739728466,200727545010089187232423986059018802771,40242836246231324307301269463537239,110356576607101798487468609130603525259917163533912,11330096293040006539402480719477573655202960990,3723877189607836898926196954719,1595459959802725429652189596414422045134519129371416161,3248480404358008888690196354659,206045106713726217370185841072614872677,1030085803425866628615685379688,52093929536524157818480,289791500535351403848500148974770361971,41297402677987046171928926058321526,236968727547448260767086522290024252662352056466834517009813837435,28559851264039846780347651235780221,233962301555014424824607943530302183040,289791500574969112473386983034631886466,343615741612568149783125404800753407620,289791500535351403996074101564446774918,180786690877151461277913056608269047432,337644682622696886934710375181049501321,2285680700788936777838617091463246070427569339162531849635229271113694373353298418222221760143,271179793743946081863423007803809994384,25962752096817538851017280993007250,200727545634048443732645679314963469973,36348613544293647100473241506715286,993845963730354090201080174089524756296421469681981079,157129178440825475785569305188822543174088672089753,30506011845625926573000522282571419,3723877189608053087101741962913,24016086405474498940258565040117411,372203474579310141894088338353777874597,24015403015424706445376282910922406,568963797548891216182097288422435308331892094928324394118317967274106902316317765819358093305891852654248,676028851321003416059739993602027371011357609862211673239821733038455711353188885464003507406282143948260627303306925,271180037271499730046202059479529035438,212690516020836410021160769758677702323,2249014053214916028287662330619624732235617360519698410270338714581036883280179073013202556597,27098388727737259745465289083918009,353584951580955029456525739244800513730,4152127990820226573958276153550868164364326363594021326639509989856964,25962742186043669632272908510729925,353584951561122601090581810463697344199,1898643865285391847522831981686551164674428887631298685416811294174838316702647537206299465418,289786957275600183955413381805773592268,350936555684355638941192705867319154382,3169280052597579692217973642962,487093656700585582887724140701718902263125542491391062947515176659,24014927634358739277657348667315924,180789044280397931634582743388680099543,24502874167286566609022247913330393,25962752096817538760938691644266204,36348583891762914624417102766184160,348267877318712142683245419468543039204,212690516010925636152086164764332398309,351586159847331051444157930458828609254,36997502145959058920225662143010537,220660610242190476886619678899851106031,26611551472500956462171267321206512,285803329829580036329624637465257285361,167502038204720104756529083238304880371,271180037271510610378578591138880165622,36347989616469513300632327317919481,233962301564954213651421278145392121594,22068687851210498055109441380161276,1601236612740549452851646061469312503837976631252029452789140417510252302918046831227150538494,26449272401929003310474641363015423,3723877189607710771739761481472,2931588303825807262225699215105,4912455596463820795849171539715,249905249039367588420165059879319672580,233962301555048275485498986883753481989,271179956122054274515806374113321948936,30994037522091017587401644041541386,4437086614293820249295156975376,289791500822568000662839593871653607185,289788985605692233279457030375621662482,233962301555043439782094429789128496915,312386348539688366926299757026638239508,253903155390880393487528398838243989270,271179956122074826697839982942993782552,30506011840789780536695022758958873,24015571418791378817263514471896860,3169272790188170816862733473567,289792230989302851790598324310127548192,25962722379007763540757770020624165,3050580465614582504431130122023,1595459957349382108992000183049648198050710214917855016,1742360707161502850043958919361707052144429,33103002145452433817909320525551409,271180036974392908297564157524103141170,33103021987555305858152680596969268,271179956003212031039557772898600752949,212690516010925636151978058582066206518,35537218121317955232211248051066680,28559851265248772599962280142051130,30506011848043777960030401059362619,30506001937267399876005604162311996,180786691055414826935007816193742739261,10128663332319808671476712847444479179018084680836048427180898602379800349846833443300592932973150726165108545,30506011848043777960023795399169858,200727545010051708318298544116743771975,5397724465529006885500142131016,271180037271470711399096520520044910409,200727545178482882498184913062997464906,26936109651121710621469832621758285,204720989894993614523602821674072414030,927990703253169466154378442547320940739615716728248147,21905774902143333542426947486848853,21905774882800077508576728058009430,32291636424574613711620169785251671,23853123972658047252902510973785944,203386325559850936588295129537867519833,4437086614293694133112160032605,25963197755239945819331059543709534,3169281252668745956693143197535,2931508511770089520916028692320,4912451969686361943163406817121,4437082994599965161911707768674,3723874771756449871246443419491,25962752096817538851015081432749924,30994037522091017821621812698257253,5110366398417513960406925580134,5268822723446042635594013480807,5437272044353652465894066198376,5476886125610784634690838173545,5387754442782237254898101229418,5437327665273008792122359420779,5546266388730122256313482352492,5229169955971864506967905408878,5516497788721093635854842369903,5318272621038750063339484911472,28559851265248772473837299709253490,22068687852418981315028874801878899,69453588567984858931066169191118180116533009302140972209993507866977392090198202862512651983016171380,2931588308253061875310080956278,26611719832346299201820073306658680,16065570082696290027129054286583673,180786690887050145741343654714395563898,41657524977319446616675792362226858838780171884412,4660951429794490644765523417944856093505020080024089797450850039611413265484080397465328454813567828840159101,32886730854124797821054468377034102546341315057536,32887310717063413337113088666322112093838343509889,904032306555553959089378864881746533872071292051986307,4745496987223230551831852147058632899585438912133537186386656543184774,41964343434077515671559410883274785456875522759202093493273469692433209223,5796875657426907450951078237463331395957985266844560836098429167081352,246074092965042246876959133093972996074374718283801838390822501420063751509897,55635704398676391729034,27422946905149825990960749471700876,26773830569670458164952863059580813,8762595218031459423623622881810318,8762981469831269181649889574098831,3169280052007283877461758482321,3723877189608053071708310247314,993845969037969559076463646693601009167681156938831763,14274088619337862673033919497624092194050938772,110355506171332270396523925940045996997198638978965,107872386159347065404812297706829627713147262336835170689193878,13046170502201543743410023302569245081415803335084165142423,233962301555014424824607952326395205528,43242939167307185580800907216590746,25962752096817538832985289760184220,3169280043742926342063968491422,388070205934956382462777249,33103021952493062383989320865028003,233962301564954217783582002856862947236,27098557094836009810795287969994663,200727544980378624075911516424575162283,297767842154864438412470994213272983468,233962301564951795799818077685403883437,24015571384942783979584009139689390,271180036964461581656322210144965105584,22554891214652225171886366141913009,180786690887057399443330880924664698802,25962752089563983933311912147687347,212690515951490011878973037893922068406,25962722379007763540733579691071415,2703710616775713404783830341561,81323424934407590824750492075301626341627442713925356645870562937937321275308074410455811748941690668819956897724,38133366582022163029149299929454526,2896563935017990779398043879188531699062719,4595504256057592754539315238848,44460586987778244953636380483164097,82977532836717796344053387033236251645972609286344173895078576215472829584476615754811203872226661898656965990338,102286268355,1481004571746467187767210688394810408146887,36348613616830967416990247798216648,4437010450491282843585693620169,1481004571746467196229691425695015607834570,30506011848043778176238358954809292,3288119873500074831258585700302,271177440806128793928224904897704499151,30506011848043777960030401059264464,30830500683885788332490530710001617,26936278024267008336379222115620818,4516285765540217175348414257108,4912455596463784703273764952021,3169272794910591327533938546647,116933333969616434252208668891460359412122296522712,271179956122074826550266030353585805273,271179956122054274811332581657615800282,960911027232220818239393647272359377425656651473590238,30830530399284353119635293014464479,343610791872621556206735088097146542049,40242687687381390649757184340432867,12176773166748799644962375064497673980281460710,4516285765835365080527230212072,36997502145958911346273077030033385,233962301564954213651421284744609404906,904041075565377921906117698310321995563766126219630572,1595404420867097256681728889255074673556724579534215152,354247699230681711719838945666519898097,2836646320513669412425570823782266377967602,271179793743933992605226861512062932979,180786690877116401986188154424785016820,26611551483382469574447648922146805,993848155982842753663655574123260121481048518689921014,1921986594551649649267268345641602916653049,24015403003334267657609265698478074,2814900152450046574232880324222248418613243,6670228798411354295501745248249089763760267745608138332156,233962301535236399153582381987590576125,568964344695389654474798643872040622740273893595056333468784956998640095534042346413330605202757049391102,43245098082746723483843081642547199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 55528707045596785318387986656508397857550058077459707483875921915448761803266891070954121191690396234096133345781353582056447460767780756592980483638016584651976254982583180729304505802246021569094670885264296383292284675654676198915002874565453348927203759846180095583727467844953345399116732997224949412392561082615725502602121577740217734595509120261176622083463098635849689511719833917160908649430557402246783820453456689073803199471053732643136955256301389731142457830513318500342959372688650624839935472058730684971414063815178108516191064079899653677149656447578889696679107385847781927970306182330562216729208263467724409406128124966863438622541388732172843840708633249002118984996436409022724754583260809245419489516517144123681560572040288527887560791990797065897989375827540843188674321044093340965394386902220135040966482128386547641534233400041010048221452222242661164239447534943712555510653733599649223064261590681378366553614143817156823961910480205200146485215925177477710406743270706952044934316994038365550973504560220343837417810631836200236581336832611020912719809161639675332813410618243292085823713856292648077909528134352835909553773345574949238561606805637273193297873760522344574242241662439596688487667673205358495462725151276755566501245313451028793672266935186626500761320445879324800920857755470975373099170675842903675370521179780852296505022270413408099666011501678644949416406781934719898596332439208544178330331617745232898298350685224757606820356186016896882617773776943611875223010427510309258147814756032933950299431725302319651816971749549330477134535127846398460285677065027358711917750904175874584457475103163782194990259945429690731589722318207623460396142806292165897674571684484137467835703364077505363203300519000183797497106036235366180533843681927367507814908125274267603039928096613798907723854311253394400097524153686787941502058139033362769016473219429474194532011507823737087347327485614406618187179859333301393822662366030920608916203305338621679708200198614026570868067488454671588661498272324375545598172582834547857785901725797101209280188975856783857583432299043880276063062587779328282849859800799732358375248550672716164134991799509684354659310491197775726709483032037607611758226318915572070561078441231571362259043886307217991913628254837826918151010257299741203100032169398732186696689121134920093340323649770078960186308560961247657067949931490418109324258194407512756016527828975612353321162918459090529012210619992407606173336931610215523495838069843400978400680751911451629710384153206376970346206929532701707503259029283174776513013122773933225029604476611370018307144007027149906942626395477213158970475216055077967249352746771727343200807345832653019418016593540870692679564980190443611548493082680807125588457523004145253114135558196202539141681837175345405936737350915748998193230607552609373851659444995278115885342242904313282008079556393868134494093414735106010405295242212268652823502819130330605590381595442343826060083403365629975488759952646815633675451408871680241380808168448627315808131965536065130247916640207957307858329794843779334342996595151829787701212422769026062355524533383731811182342450232858110222538389205075751519649423732739572521525948024414748416657103239286190581082005172220660996631922495806646410981322351891747576378807964626746445463922241658236171723620054227928206624061016454827243479019409235451480948123505197390986747349372604116167305127044465186077011785535537800782315354832070856415394429287927936863540461730465523601110281594369920972739773319416871847989559166960420595792098003581155834124305139940336658982442293701559995913379948180390143298484587701171667264880832069260540886945479149423158697705550868058219304431354866084589509731105181386053001838406927595365154900202950396025310566901944680520283842960370020361132921190808270887961778866663153986039097439576375418708697534370722688496572366476691620357404270244682630674596016766138661384287874943182131516149305261053361454500183584160184026500796451625940879412137087499645345546582644774232844585612691144344496794198060286771502166940251627414840369681798794351211266732598916022984)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10293795232671027029967152035436274833379762301852905881030949118006625895710226122532350614554982647679686665,2373971310124390039708249346681830655825932,2373971310124390039708249346692825772103693,40567315194272303165123300609857553,44715231907040337172501,2236791837356909111768174394941420994562334097714549379619961900329189222158978337273820223511,167499928754838755050949580065713985562,271179956003212031039557772901821978654,297767842154855974751142071091638736927,250574081738822964200127396881602025509,180786690887019920234345788377034659880,272548555362027718222416243193932134566508173901170055406828442919932702025770175396845611,289791500822568000662839569655285323820,204715715834702797636837746145348458545,167502038204720104756204652541050853427,26043871829302538359198280382486588,3773350051625434138254670108737,350926332983410195683655685715863607363,253903155390880393044392170315171993676,117294695244824054399238704221220681246391836711011,87987705036732405075616722197387228625768682339287801393223784,904041075565377921905630841241999991822377204750489706,271179956003210821818590253090073221227,33103031854804450847416890883315820,2248360270018290800717692246127,33103031852386599208192030580414577,3327631278971260861929099972520470097271370079458066310163433031110123016420071542,13167719555614527817531649824205329782929833043260092815479,28640545140307069604022170619484282,330042799611146500409759867,353584464723875827563219733036420634749,2814880214436005599918490365484335859308670,42270255077785405874425325301438591,225985959915726991514644381635134494849,253903155390880393044806541060623800458,5085179765047258916011428637939731476847335564,3733681566197788195914233518221,1023778252741565632822899702773044171239086309555411093,233962301555043439782094427577488283798,3723878398533908756916214208666,2703893177414832305747809310877,3307929332865723853856846682270,204715716399280835068522602511046449312,233962301564946960096413498573700241570,25111423198109535113332885581654124277511383157483258131880101,28559851264043388645290593989171367,8438462922218652144573797151905960,2248356640289046589891889731753,3763488853013203693685460867242,2052698227172434172356616876867954600417451,14318020388176185384215104365935133688061860012,28559851264043978941072362708146350,24502874143112625009266541457873071,30830530399284352705286530546440368,28559851261625537006028346532829361,3723877190198438932068794374322,16714508171728172569941815892154547,34888131550802225155689387042216116,25962752089563983933305315077920949,4549891071638355204385110300131858758770989240,110356576607101798487468609123372257463435822110906,1592550110132024382740481360176909799977499658362656956,32688396343990194300579483352346091020720847878636257164586639049441253565,5278679097571677947133996210366,250569294921735001846295281856107616447,181448059778641439907432735099429427392,234620424716309014562779574406723246273,4415972265571236923769334239126186433024465090,4549891071638355204385111628441567045143861443,33103031856012343595320166729423044,28559851264043388645262002928752838,25962742186043669632255315518953672,9456006026617632002532508992797327201161812171,40242806535669791162333527121762508,426761587546799704031467726,21294430418506025786934206514259845263562551551954648928950479,41216391921713714413041105025013968,170161711596484910754253942039917304019,43243127347495326209808013375740116,289786632727332339136544192658194995413,25962742186043669560208717403035862,26936109643867417779956117622102233,8762912169371864912962428359252187,253903156014802173287360057389281417438,36429317316824530308452022712277218,4446975634582358083198315796708,4446975634581871650444940318949,108158837879176643950506191402753393608966096918768,3763488853012987520906568308978,204715715834739065411480234817752275187,43243335325048703648575686997055732,36541956938209240966662420811063165305217582471414,1069699889406013868998261840122,200727545178449032575235703445299697915,1094475712591382751701828148608720794556670,14986318988001377439876234711328217050253498632553856645134578705270069599452300989908965445605641,233962301564951795799691959301502408970,307071221398681841543849568382419933452,28559851264043388645290593990744335,2221506200552036976677795304329713963243792,141579090401137039014514891049058801939,128626952999588363535025632936630347485101756389653,414709737232164264875881844027664910116576364561661597472327997720,30506011840787714159041205748668697,26936278010966315509361283783072026,137396854853381059034636891750490937413213911030044,1644360053834075383029894745736218262575391,1796763348301050979183616621874892530358560,26286993318060046824709805784013089,1005714842826402070425322271263281329109255582043670624394306838629350423922010386779686054068747349268773,233962301564917945434092967102612150566,128285755777828177485879983593840122152,250567915232603412913353430185436879148,20446451664062114130562110789818670,36347989618887069809970804823988528,247185070290298163915464204668816434018582181617857929645446599292033563544384681341098289,28559851377683301132772476497959218,66502338992068549752119530147614822992599975041332,196734181541972067974628985725641660725,3169277634155644667994081368376,24015393153007870083274670648596794,28559851265248772635991076624144700,33103031856012343342865699922680126,311059148824475478297567515156626938175,167499441600669652384740437931504212289,14318020388172696730525442357800960131483146566,3288099321908715335158465960264,33103031854804450847416860818053449,26936109663210968817620531005495626,233962301535236399153582388585734084939,312386348539688366926299763623708006740,4912451969686253803995791792469,1434238458082315328060386924145424450226966210208149225001268957831445527113845868446569568602,126335341643389042439191546922382326980834158046609593928675356266327615799885466276305374,38734209426876690739063992791138856745017173711327,290370052702612806724634219032682270482215879158372836,220665883638968400831200044745595853286,3307908780684068553995091122663,233962301555043439782094423179441773033,233962301564954213651403263748224850410,3169243775968500050368572725741,28559851256786291736534893338335728,69453588567979884059352831985548888629191117843283054827787625795071574949874738915435644332286941681,3723877189607836898926196857330,13069936163378770895288750537315025535855667885306818959860,24015403004543045903271312713062901,204715715834702797046487874998929103351,271179793743946081863423007773744732664,165125096236772773007839459468350061464365807003054903571023005661147512590936405474122239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 84417076301859343370054546637337842196809959564860141141632168304586173712539628665452443364030731605939131773386136827367043114817004689622447511323072724365735037217667623174812232948676506657099577636241835601280706146201766656859951644474351378830421929430626309940663125609220565790575703263564068251421875468486488297952936922347296365917101443711764795962593380689912841158295476739342809324875718554253464241604700950828710686122713915600742238433550160763448003752307731487877744273625367267844140918336349089540877879258812314521565181541646120324198069977654229180359078261295559662124955470024657099701896366330321549778543109700799960232464872857720282380831098578664594112233899946385134243270317716984095862839418327083967049002315952234612666467942698163818499189996200654519954998150807791605641385219716907284821491245052016632720799824513353869832600477927156672578840007515290165301723287855683895068186151355491940071781331207427147970946886021708097109018275964131727568281455144372498818666085004977083660614300525603330651254534285307727380963767931725429474261460984875056360699633641963559667425789384814620519691462402243489905984880403466699663321262932994292052063385140089130583110392880644286609123799317763746644091660693077418736280314925441240427935777827919527783210868235732045361650350572424521333165902630608848138004602630495093951443282850784598007849290923968635108490961212856547466332095884496661869371056324731275187704685729510868994278130279286466179779516454000458804789917809107712854742142289630177174176081400796194667243751045187154686179121250101741164396063223357238474259040388118633289170497959315189997720582438848769274329434710166612332384090181651368663762422525206230308338238082004577282763091190747052502663205076525308206412583160265251264541759715140076330628587136984179470060662501488871747409368756671256952452998101466407774681193667000360395256289146917058334263772584514750304842602408293175791720308535731360549118643704877140550670323133326896230439625521376520965095719769043813155964915400455619636575928261605604164890172118397130749551416314860458749571245658530542840755111223804247734181711262927156666660786193117394950661789995149430921035631212377414804254796879468429375381945378222955550306011509158542325515741948012040412275758682533166928384642490234045292810426638392823057812493647984227367322892573477339239118908946242742534289166569131383812622730052366029132548628095063199134634998910458563494964052789849777639708571360526942704740013564260790055786564695870247750687801807013703499127042057880317271774713580262683769912025968148265003972841423728457623930867381822933125910848155560489113104350243297141039276709131789177694676156669599872890351751430076025625770937259168002497656433252328085332595883009852960435321571495328375798648843869474688055273286689160816513457084685447067970787255040170446593391052446407977245487662027635111692462250345025766125829070921866008122646922092655638481651001696436884801815500700275735389994199116618151847019878977983238177009415920105732984479297049622900553993861642932938769222440084256498652953093150359580859206115621884875114491536378802353504263557004872131738949829680114611243035581240207767964969836934279228236777504086318264745963368379484725593899864604338808405896388676196123500286644529633417848539245018656588997102800011603246678657295981598418533584966189604815443434813328553058284844633753628879677913117549714868144761426899078685507227915071948330889249420)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [356243407552692432836389369606797597185,25513157709174282682218376104739414928141933905928956340705797,196739780002063761798353350045605304839,24015571418791378817272311907097096,233962301564951795799818077683256171018,25962752060549764190503218990455309,30506001937267399875972618813479439,4549891071639085450359005602841166739734108688,289499880992531736762309689767535046514709900055846645146021253670122278722068,28559851264043978941098753941576214,233962301564951795799691952692352555543,27098319412768532356438579984407065,225985959965216787201858560815813761562,26936753373896624423361109497649692,44945903644966468406768773568964820125790593194525,1592496034794521382681532068631805948381381938056862238,30506001937267399713873821238073887,3308016377443467717804030368288,36347989618887512621907166960294433,92083212274068898207658941302975075393083030608423,20446095137324601907096166590585385,25152079700950013291950005302794794,167494411364984899487684860041608043053,304670559426058207606774318,1867710137119002401199807753856575605624886415656215294189825019258056834310838842,196734181541973276900448600354816367166,25963197756447100751516811624716864,200727544703059504717698561060331887169,25963197755239946611986586878253637,26611719851690145459447255248673350,28559851265248772509883690526349896,26611551472500956498200073198606922,289791501060241607873256039778228804172,233962301564954213651403263746077137485,289791500535351403258168309819045747279,30994037522091017821628415673834064,1677031144685535290778904084764570642160210,233962301564954213651349200759338048083,353584464723875827563219691251489118804,11463955210739044098345037940708088165239790165,200727545634010967032489831789606672983,121319354978374359577964099074269142554329829448281,70713415551531770107624711797514899513152329590246059331099238,23729359549638095387797845109231385463923743374,1867721901007777386185432941210706439836209091498423222656634210756972141646813877,4660953671999889859429132050008112027724685017071291779335148593499380007011272341293961518408791651789151215,6179692550786761807655757157293030979974014347038639102967,3023881492450000537583694610286742278055059973761162520521685341618977374124678143]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4058572997104671667525595102986707201616471194159130498207061655130588595735895483579349009372759753940203395988623873850524754382049555017099883261046737658635196647714902220228843282176022592083869789651309948535637624546889769943989249628346335526731263647921104603815979922663706369595039048429441645054084799441599109710389085118733498743250975410845051387287745774375736409726011347959354977271465844854866018711164012900956609519846939758140748980231039505091011557946952207491381794228498409356435517044926882133608657640971564684863871597754138756466273232490903700688468776880407092415160237049963231670007341504417308287800221073667668161869061324012683214224320420654199575273395246064040031230693891292522782265082606012462930769607207954512658281558613001996641360572816026690673074034699416689153078059849853736261951858051406843378835794300770839826164585417265229642640203974026596349089472813526667774175131675397028728615097016924146606195034711446019298103007496629024281387259836258071316849490815379986762885766913846710703090896444256588571911969678242279243329660632836743052528458954604939870653487465248317791048767774208785685451486219411147650528047276146708757843765634690435801640363055734478740844115196004501031328448392474420302345453358819440824116442427920125433176892675656798429784344632108508289280288588045386944168446016350621813088313050125553546933373540512585797430396138304232248060569265327393787480530936080310975979692669113436729188330129048626829472571861113677887471447450760258257117660151684774029232189043794987729487410442544010446979285063345659083924090160164562787204606158246689736614790993424109976186523160427505715071019767724980626714822717842967736766816897303911790223315331295969487778737204763101960030245442208549941171544662679726404694384795578191396368291055488871886518479719156205887898769971032389238758259143462503699086546839772729852935005407856954515830352683783928726399672193753987074530147764207468395577070133073769055798666864027110904075180096291890430447466650746371337788969474732597640192559198812405299753105209910922333714582795397760444431145890990280500961572786453159973173567616183529381077632876357762428832995670126743372283711258020208558018666879244670279025539177952379947434248269069336598886336513853735769417720586650938041023723520353790243274219512206662949587084968849989239728708343514365356975936603860301559637077440152460004242858030391118634550319726365666058928337985299711243339216107930862792118816777956368620836957482996608090646156323808781725332098190596276792872837343984376412452466770350544555412130389572584699740586787128927975889923888315629049462741122122208286616539809000132323692613920857484450542622014694589030319385897431828258999129665812600473513709732770120514316068183542522099443690191660636492352062694242053182240598416945188238260583787216096053369716460856705895930778578387227570)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36348464991490261164546344451316741,568964071289049055106095213530323158263869560173534472689012649463518333055535206793449909222739976232130,3228125138914720278286490373748220453130530143538677602031218525674453305029207406962631039159202611345163195937850498559]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5957643928993062695735260462091616407514490714266029847400571214634002807560924340466175948852874220488288019447780350598625048083764133663875347701292737233757351498863935155010740901573493075558736940605650505258473467021122565360882357122089073582204577779281127154043394645409283892728161786641608655822196133382344056860037278137678114882310816497055204896314674745153413542320679275365356776924063756594305277859579710968032083509909959922734496472716325853119216787839704222164941312682870825930292809950153928275727736799423894109120269797693747429799771768769452862374197506156431576866828853008973582695118135752679742554092166933282121253889139964213394671206744883122104364012004333184361750772138513429118182789460070380401696804791826678628242872056346907127046480246785030110377980871093051108749987769604119046665731389359662054051518523734602340795732799705655974256740079507067505709701261114388020034669710795205231769207545005830956842446683000498506024451833340932090902389605604582340414547165587215315620033645601009188546259636937082180749473770026645851953376568857457998722510912133075153637856220301145745910311168518863558112468975249155801012641207757484644256508236500832502888247615455090781713099439811521361401356794123853894991894232830158511671254717165320325925765373505501992214776125740892306527312373861210374558678142841105957916084535375847074717556243069419905945863032490233903545671063936607334018332919162038394885895150045296987005381752049613488298309211085206589403568873002536477156271511021076117334808089709174364863155651736498656646449708527892717683674389932931247656613818315842755219629917386174395387784685556986363082090283037843155013864100067725115100706217817414462225756275642694870535153332686722880211654631433438984858719426466228424770532495945959776029519961492074354592787853361437767689356087900830392225241002299100936631591111217604701695516281771402126471187443360424212264496322312852493143802125684615956636057127326946637330212530939541626423387791720571494609718785585990529749239056577336115654696276557964037467317134502608787994237264364385954608840220262730115270330350069238798402912358715765033712687993884148073886749076930846424850179456659266551095596399051674380771777891179860645857210045236773712115690474686330198873883489723469443539011339326063024800535826585471579432961900802177513183019011850191723793952291861318648175213607027795693457052062794167048840063639549700335063226206102464669026702442888813111769338354624528098082580685346097600678350151189718042113804066975123121586242530088717382461177520286791028130761232038524169406671791400352050121961271609602174933324205798630300963360659484413840388874344968459126620)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [22068856289640299525054743957773861,8478225339785949216873871598072200793501074070643538846043886697879673390047359700655197372128839,180786691055414826935007816193742937673,180786690857339584946068480707029900874,5486522377953713192277177360387315661870833227,253903155380969617552058105838779997774,26936258217225494326579274665303632,180786690887019920381739585985157635667,233962301564954213651421278145123622484,3268310416200443119517873315414,180786690857339584503274565343962734167,4575714141275981034693186756185,30506011845625926573031300823031388,1481004571746754405575902668784075293335134,233962301555043439782148470785096818271,204715715884220399208252957143729348205,25962682735907564281258820534017646,93547390294867470473851696932787633774436465385071,1742360707161502850043958649145729409916529,38182514110632894597184271311802769468690685043758144837861433213944771146591518118249032435438560382938056334966,70273907754914997984710537405506567964161855500502030184220575502979679488404696275725446248484937335,225985959965216787201858560815813271160,3288098111949878052395382513275,8141604117560938647612656664960098464539896412902682369661,1045419214685786473005389136737731390643838,3248480405686282557185776164479,413050571886818513557162718529514597202821023421264405297381875328,413050571886818510998642709052300824573714798396743761072708755073,413050571886818513557162718529514597202821023716574459857213693570,413056397454079719076291439031158897772930573694038174771670261379,413050571886818513557162718524197441791148408075013077004948971140,413050571886818510998642709056953284857856541199861490045996342917,50421212388527650268389001905652610611212916086991728417021574,15238876378191021314306081614707999578298563386812737524622683634933628784556413918855,413050571886818519768856996522946142626420457884054495202635783816,413050571886818513557162718528850388882836035902416506952425250441,273224680303421670740179557318927286743584556823558578380844006226447824952971,50421212388527650580708339664977603617193019598927281631895180,50421212388527650580708339664166307235465394969230381661920909,413050571886818519768856996522946304875793766783296993961932070542,50421212388527651338933676415667827536724294322537887292300943,413050571886818513557162718528849983204928565484812501767241703056,482193215944415844733399404298354598231603941964628541090314249158627789217425,413050571886818519768812395032549243639414215661034739438113103506,124836875290140846606795420587687932545421831354016486727049361183598346428923458204311187,50421212388527650268389001905652590799334518044980771985399444,413050571886818513557162718540813684204100125489548236803574701717,35340325053575630412724629205708872237877696766802283253312006311779606166,413050571886818519768544677197151816736506395698738427262981480087,273224680303421670740179557318927286705459637663524345611913563217545243238040,1022663682437571862869791396601760533099275456565205818569208261095798115626687854427454414489,3383758007943821058679190850518257540736241276664589216979031293009562,18335797911925803636355489247426337775885265288355891766340000166951171877314165317275,413050571886818513557162718538155147112607276225908369774094687900,2371649067736199696728109086220496970765662078347173535726527318137190011134647965,3383710284896817260067853279902907988929237789067359517764600765456030,3383758007943821058679191118219756725526832120741275698392809341034143,3950126825016654600051186443748474754185356057831294005977676961862256783574277792,413050571886818519768723192051755202276486487394463692400615333537,413050571886818513557162718538155228242245690832590065563099831970,413050571886818513557162718529514516073182608814582709508376731299,26936278010965872715395334322429604,8141586158628462313562397142892870903499510295450670440102,4642603440592596226049597313055101891007272699419128198200122531050461565050736534512345899297515653973515979,200727545010089185166370624409654501068,1916619174420104952083103929555010114068173,26936109651122743585088175274860238,28559851305147899529860511980494543,717516321772470684812448038155374327581637020432655798599607492304,5122598870948824609134304123760368633075928866830986997326900749475544,150935252962368024498670614836075697329949770140269375434910182783023416415456450608773084229709602523,69453588567981377486056334295624169738186400663796399964628783151831873166711830616022460255348825820,3383758007943821058672979736261100388124545688364745759896865171676893,124840336017452962931507001669341342446393834362851110148886803817868996842812869445787405,95714720398678931523443889001277693765,30506011845625926194667358667448134,10055266896298022410346203364097094376886279648068127143473520847248405189431539848877305883959667409813610316,536890516939985412161899077102841769764862841343041077915942535067624719588498199689489123202510178942150977316298573,568963797548903444366198479012702421482432654964109912501284566215274056924526352438500849940501815730027,4660951429520617016248395263308468023426243691714135224050623622586322422043890549529830243781587675656593384,69453655358323932977351664327494649694529318029940970237566057302864026998540208359056063764315512831]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 370864960802651102034894644273578190323416414891472341192707724536878660662173129151536965111216144381478428215802179177786168209976281599856235834011352567768307298371104158418416609434802324528657721591838343490918341776346506399835513351871835504659437455724603455015959659940770519183658590650236287180732488286130013571696118944929995840209608205542942977849378970016964735211694958395880607641272582792211207279402786797068211958514574479052489316196336860996465074625656965624191964820752027007291175708132502616482970749646406568333945493715227938429471776172210364125739694575385065135732954192136366013219349763529809159527039495133286405616941121050714953217240026630798102913816954106703744491891650764778880943931378264294034069723066686429815373130647883383917688503233224261127322898354753155547843924249682053988983846734630938210508979594802303714908017232742864065945291473046611054313094161891447055604310003812216872619470929501772074090314389403627425268917969392172172406461626047317473660869914309214955399776503779087703922789432471089068274018583762709742084542644129018148811841506676921853560831190398975298613353044975741131792315482378485363109105208199412901497018252087043219302859007786748344575925092422763466712168959416253577584746943956843176993106701791092290326394172155289294303381954442749909877424374604164230736834666438878927125817260580968802602171080044182954583181892106338397654347116586416643723841838346774291962672826907837111218134203793618395852998225453177426652253464565885820948852194268179314949148529800515120090383450392359547762057207308388463698318193746455415017468713961261528410797224571818867606304015302456732197694335041336115537520001793980152348431232747279553409589412540627514634316996106915524264159614853079866973522469099375911607875366615742422460653551900050104414917524447681533455971623202991733547328439247621652901034117907470051479249356517167910538325684431034293887317126305950983075519934696625241911730618155698613047343734009791403435768939088956184355834066317661606783064915676018875079225614467665264844850786159222986021586687011918554115266656533320451407819181637813785433000318830039717257236977657420625620179151606184210807767532748732722578865741469711836689547103009570720478106122493317522166519131995233376333121797743829769243959610608475826906964798618801397867266845034859439475819281597942318793682673704870156894291051381951109815067445199537013309252742672299572998093695307813750571187622029825105627582191818916346601903807884357955057048409424772662350937792295627558414929930091054357778350520447926119958267918028061043605736030657254235692905532176568551697093589104744363776591888526516062922856051410618552914886960881344634026699540355273344178143864570909761343745998747301682669674647612804834115725169825617178655261338219528699901527397148198709306810289769231233199677666636914377114561454337627029261148698508536437124930473707839565521339843483902454280823021722327093129168481151561999829067786470390765513964393104498586506717651932496084843920892757749)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8478221260739914243885264851308348901250690365705128810066229186539695862182023402212253971357858,8478221260740521350192304423493136560538190626838859705343026733753978435801947840820800598941953,38182514110632894596992761082851005660008806998999887679674335319252970702175121311574830461272884885374560739839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 163021039900306520371038588335322256929509121940924333320101899312269531713820499127868220624243757763159897328621311766282216924049221058321945987311675073656789649077165019679522041299814576381047640400470154280721008267157816843404680861753583872164620891727978350634101538152394139592601912691771827193546442511831022859421066196464713255496323815188068418901588454994307234949804896101298563367752307078019373189348817681617463060075431491449208977293598041924348686643273364562227783652150819303107906070317982533054385005546816149035138443668404503695275640447615012175279390947454715817936369374916545546190862527780306573249780793713436841990646293096903144694006339322980965816133828742054041938623458084655866667803441366003172422214793146971616607352032575601195104919482096439644297285401779528413304806486159560671103455163078196914347809243393415560634766885427671392532480599254063040424120499182332181128888238366529857240797281181204585611820974740056513898086371700469464673625070503316198894993170232006834472290708845076833162308534526480837802597831248187405113593670040405208910424987093291714930120278339715138932480744702318599359332010950434906920735692055871636920545673250239187072659706627930231053357827411087488918080242130557380831317358909680597373621282540510411752780444934563376762646794651036921873693987068703471671094471438666107161994757049722781907094161706121216243346778468056928628664822538182483160457687852718062691863965723104806853146617749322138476302314401852681251767920360547838788416978374611105971500818213093481978565539015483900696262859480565229979221912049914567871130350762054833532498307192226990466032208989710453581017716871371626806951786821409353325089476854059875728662174615307067229466013704640788479115841282651027039541153075063783354828578968111033201275753769868293011240390986507174673353580191656751316318121935095444910633921434168111554356817155584841426967932487550352216986932990041451617028202637516299825916198358516543674848665211571166441632299628968771029799113889436199452155357903810010764308140469259187394419989669501076284479453428586278743343049885293939461287704585187140265340238623977511745453007437179462758053278879159189812474714410834131284021945039060691384357441647751905752844441887715936241416388327574453924883299110927773826647027898050160106749838517846889145240516947391607837403010633849233342600525059285822061775961832379970580132461053959315476287076150282063032822115605532005602935862037846357388745655634025203297156267730416318443042682459359260714578053944290665525548490636453792226808436307604367924752712156022190921962220186597917590842565589128170512872320497042490363032159569587103804907159518419442187871521391261633331173359914286656894278788)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4437082994599965177304870330884,1034939118742665312974275494544476184234703413782364329473617537916973694648585009671973216801,233962301564954217783582022648610595362,413050571886818519768812395032549324759149109953433393027925254697,289792230989302851790688416096840196651,66695873811487286320617426540375675696233709014824008359715372,372203474579310141894088309761375281711,21696115886713367581569410883856090192613504910596813965337140,44045416305796941449048793319695864069438562763762934366357148454148417370874569423272585332371724511715858285148055609123383,36997412993724048609446432386327096,40242836246231619959596417774166585,223313554942628405091871057025437665839246718455744067389933090070576318272992394353582654,2052652361585487163422632448300564747493951,363543849076333860906021673531686058049789190223248600166165445502044092853707332243122119746278972774770319707490440451169821265,18335797911925803636355489247696095909405788204210920349021809375702706648599436042840,609280023460930726649110208404278761643286620903300529906182131653110083508567721955515474589711398445657,27719745601075782112699934005831656439541436601508864938299563998860911200,122767925149707284351805473040242105401274240809867305646068556170634759741377749992745955721419530853,122767925149707284169650572761827807479349090300872135334252043679356042339536077971707294503246340717,233962301555043439782220548170882392772,122767925149707284169650608044990965130414044766921310211275250419820366918464684929447610241368826659,122767925149707284169650579096195417567711824135510963348108696614841874943847991237721493120244359999,122767925149707284169650579096195417567711824135510963348108696614841956192328649615799695299565429620,2052652364263082182445058595743188119561078,122767925149707284169650579096195417567711824135510963348108723838762079326320520085624316892400427958,8239037727983980992916327681900936840160676269929518217981987194761474850514512195505969824137766516560077797,738881968332378357220268232086769691997837458621210807558278849510,303966758131519721527324980583925699337028799064108304829978545736896594698801534284485813624567139327005560452115385699660833791]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8212020125814603150881153865488326148332629746041285040578642647006842448406225723766466007167975310841234214613152685004412459796542346829644832828620819745139420192189941312918976250519383588206688104296402196487655106695406209937560960954193633569581909508154721957335533441071356838739818238177442866857818005679939148489941581172039423297046679474502563524828916427948194153258311218837990931576265496861290593246990450673860941600072458870414244302078462566579189876450234592172613393439992788841053451012938295694529192593708226658872579018639400199708637265430949718050895269714129716527979395185182098747955315369681074965788479735086066445582988203697955235711442907252113011867813300884108012267203154123568255924621134407719629895176289436013648240700931583093223723498218068912808584322718017170180786253522938516979614198229812493753757379909264023162782361889626829004573308429922378573397915314431068230426700659677391290863416044019994457105688356771225170021892987972040382150933116018979396356171511956358498261459943810745335697247851220324827113596816663227074871276144585343959323304265525800975538700830415899718211643272497827706864878885110355618820734627133237399563237734340920022569889997944268705763541061693245840994947573349370918487092308549625843098996632207072238266688344259820059225458396302075769701846516970253293494607301074875953898716605065638775882197948294607888784457309027555165762711511138462173396524061097149596509682087236000276697933724207651926635942478982816718691846819166084818895976055879671232062377947574599232653061677963596742587407591337571132207841278567318021757401988704022875584211190176169560598756859668494393192461189580155409040540853463767151883071812165517865720504506882642568229494512326308149835077414311849757243216974970851889945770480857115234118486624986765748005199068084747754633613748005616156692173846404419973631760196273208815179621517393820319917404149519367825077785674650341251951544659190653132900697197101488787209097436598078474890301787560389014393578900756749476029421464714565291892463147916442790485892071299319926597624639964015979044675977479272883665486646455735816838221516046800346814280445105098327379370753965165783894571044919030113434756959101718381989359794228704304698199266755372053922989768666042104389055803678308026691127295663587261964678416694507097151068985334133896780211655495883911260348435299695438437695689767440246272283521028227847431681917324457968647448837363064154725595119984140242205398842842642686833650706118059270190711734073792801682486443800041460966026802642288115120688172781618267483860173668986473809003101198689557069885275842324576282951889875059934861080960309511854445671015850501306284601707753425316974677856575393845044299830541974008970709481500779272296919442410525887877651315085988988200393797818439759185543371878928039893214446135136725531464515063913824)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [14986318988001377462115549206078542183558572282166865643079674879741439788302337302574804439770263,670519418897289239574988980171868136772216545452598426,3383758007943821058672979468543253691367183261555662135700098138612891,3383758007943821058679191162821254435045856855719267794577528962786462,1829384642090011894515810486936046852676235226883728526275415297671504375002465939075411748004,3723874771756197669667310642341,413056397454079719077049664367910318361671078860558207747964904614,14986318988001377462115550531213840767346819469639991200268561750354362445016555893779455409235142,8239035488239172024769562361515946045645154459353147868958117292337557184343040411191137700373649010540520662,1005741636747945803804878217958489507525043268964007308222426427287299458707705543577844228293745763788108,8239035493433992661269206709063380148967297701885649912698283428857836044260945333293746341893331512488732137,38182514110632894597155742860940798335855059559141167361438402399344311904419880211441806756969742960827950015978,4529457660489078186859562703727561214520174574768213969800260565382706464997920119673378862473484761119263141062345074167,20717393738107409780127566784772086065962250394288547127701977097108981805067942834269158421265498284343711297931254811454376424899716607]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 329573980117718544831650971286043562555666136499428326326048435232757272736406478279297367388667100628096673033990193880267775132944614625131329620115257459845524626030957089922353223169545557695328392676942663014499392951352998477718446666247994465319924055357569915959243534669839898806622390166214580140466513520470473553029643713371480026689753478711518816168490424586226468387287533655201825520532761724836980105075004105451149836284096020883769244419418207287192346065559543127875769773768988488980593962671476947413493193238315092465273615894838899647865969456885047014213576053450623292394152110822344331391036147800528027270348632905375854668320399503460060681374109077917210407910933988764923925213576340363691376020950947718360130513258420858796961526351714305259992381009941272555838383730435278536955676005499042309495411494311545130483540732265296477738292113685142422076626094465549242834988298266589969441862352882756832744617728424156463447547398865736790657172835501376135520736454060469846657965531369136219556100708598763809735528292303141824648161950920658943371354514297390281615591406069254217339086905163263344860477165895638033843453466907616515154154715945117957794411778176504425893888147048044945134029826884868957182999703929523318619769268557524998447106709008352761997930388511498374888719984155726737744566427037315179160179801205626675351239979723577263200270832979568689659520879508970261871235041826732963463358907469695590203064192830267410811274008375769888332047988357678178079653238341801597739468844126941485967669530718395155905466201488238159592910918732733127207552078566382230299360935410278177116656325870347620760532323689274300841149221984069871470666012826733519090266487207298962371640490699180435471383561682969627853011918905624910891510125594882331628994398185215728233773542976286896930116157257336185043546907693863260826879761212881817262371813024884061632575772628933794335558462567584028751110000714037009323818633479327356629945433660848624989106107229103437681278718251034545706823395606143156552221639629245936863948422868639669344704311512256122470285357807579766255956542262946894934975899390132349489663940928323219346680315716987443434648543092663589926661727118681224810859233513627403307008719191728530908198997264381485883170921242795596178804617056795632474236818341266085596916759263476367153942712256562105266439898620267130115093349120536340733066843746884585460111288664734313809837726555661951202287488868888359989145242207600126783681967337261978400443551636584757276552628597787046332459299199883464036469057572902730543391866633519248677287143003916021863403589634036941629374123420398069002504468573780662368575784309721945488456040036003680187874028557805228786849830349407074258596)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [625559760996018515930504672063027481544880876600241165072136341129955032499722419983103378573594250349170582301550324,1069691426925276478632840242934,74375002863883145342908960986850434770909011340734927967063248492811289490791958984446704420875511543,609280023460930726649110208404278761643286620903300529906182131653091474154367456304081457899289463334648,609280023460930726649110208404278761643286620903300529906182131669446295576764344078575191386658080663289,609280023460930726649110208404278761643286620903300529906182131664001777868328230453964069759787949205242,609280023460930726649110208404278761643286620903300529906182131664001777868328230454701993579128683603707,40888090232356409448116312696814400433207738355219152412601909433434964421501092725231190871223684559406155015932,40888090232356409448116312696814400433207738355219152412601909433434964421501092725181669641989294731390569522941,40888090232356409448116312696814400433207738355219152412601909433434964421501092725231190871223684563805275268862,4991221952191944512709510827247851615381803998439837940991444022591502564961958861777376667852125709092890367,40888090232356409448116312696814400433207738355219152412601909433434964557615369046210046513701705502122209027840,40888090232356409448116312696814400433207738355219152412601909433069589012168366995680269663044613804492171880193,609280023460930726649110208404278761643286620903300529906182131653093468158620416552176105027559946823426,74375002863883145342908960987513029394959725003272922404011372335448765590914901324237771588434503427,3723877189607710745351482025732,40888090232356409448116312696814400433207738355219152412601909433434964421501092725231190871223684559405886580485,609280023460930726649110208404278761643286620903300529906182131653093468158620416552176105027561557436166,4991221952191944512709510827247851615381803998439837940991444022502277806096353429143527066858630526240139015,3723874771756071516092595742473,289791419692917496797961727574533383946,3383758007943821058679190850501921328018829289904090879882285927212811,200727545178449032575217684648743708428,993848158881901505218739533760214541955515054213408525,394060950054177148532238517314132952451230600443023172387649614512099809346404399709081077738940435065206613649499919,45397622261804840573160590485632395713911674952075046990239734888160855556065452563329308173100688846289639679760,3479275619725248328994404160306048305324992273,4460688102808745235149595802857950492928091922,661253098997355487175654634441617870172154383439497276783986032201011930400004856258732640527384046453297948756387603,24957606775118507545115984830955506876080795667423320852575090247887808712270274186844870319280127280622414638214316399109908,80118145535010519686782196585583486138491139652183727532896497821543608665685437661131653929567422390054881961749,11419359161535729169855591981099876800440968982,11539956791536003961258841084281499368939450443200699897097862284557978814983360442156598457614648266718727549595714850686734952736859927,184143587934331542800323021988877999268141956972995125737408637469096072471661896797374251941938482461134426140031702682369632024,669741501215052879916647627000404743661337,8117961297425506150282801121962150571137935131,233962301555048275485535035486210893596,81849756760440198737547447739416320406693246773029,3288119874385482509203531802406,1921983935365441814892974800071802889545513,8656052683306421775560640672904329952097524516780679210795,139213606577682076026877718164925830325994923632429,3383758007943821058672979468543264989886376111796100806124240443123502,4991221952191944512709510827247851615381803998439837940991444022591502564961958861771331595924086411021625137,1307903432148383459146179812072900915648001046552596302929089865938871800026022197719554172765,26936278010966315509361283783239518,625545331550389953499452904498855238809972904218708512227023858961499008336187279227556935806216927377789261436790623,253903155390880393487528398829653043040,82973973315664321578177010310100253058922393508871953925908413208401585827086264856937404372105765060414458144609,121319355060043456867103959883122723962839407634277,38483182627596004222757494514170454568473373200265285955093869820300545417227914596036628741521353772691571713894,38483182627596004222757494514291901017012326020143780758442501976070106281784747720099261118271541316278085068647,568964344695389652982585849031378952691535969153467987747438987572025771696598039414658664328470515001192,38483182627596004222757494514170454574805974111553766026840764640486356308395694696567395286312676726072949188457,4697654129345215359223326967024766884897136682575061821858106966062008147299326393400413998048193188884227946,4697654129345215359223326967009940974125243254146326482178815488794458628825534271070631752496977050555492203,4660955911744632037233343275265065428362696090675534125565967431493885903852150853042686722222194470231844716,4660951429520617016244416373949300351853433548333308135925666310355860367479502130968920141664460714230785901,4697654129345215359223326967076648073365762445402907870279197905196666233371037511863163088402964091292985198,568964344695389652982585849030474326994369436376721339427058613291922099941397722508100401953408693675887,4660951429520617016244416070392464554160889744153168108669725095274573207545499943176180549207653270323046256,4697654129345215359223326967024761456921922560627766821611607160625397083190981062950775764987614869328078705,4660951429520617016244416495373522237426871716503446335326076283854577709287354407207160385296735350781224818,69453655358323932248850811650000818702042481241312568961550563568681468970322718720206760143851988851,9101171472046152681887956701204631575579475331006020787877635012942176813146813703848513899309007579033741172,1340496007769735236526474943087450966224824540851251282939268113128541900822235585018488530819,28559851261625537006045940597925765,402582038136814802204469128,69453588567981377486026684283773839459895752518447612817224105206383427579782477008417433999590401929,568963797682459672612019583892449234938626504472612268896441061526193410665539228152694076497460845455242,311059148755136328249610803697397933963,568963797548903444364559070510432208478582009658215738450708130159893607693134320033687315080798934247316,86604097263473775149686687594759074573994845906843,568963797548903444364559070510432208478582009658215753417216405488677904073218352114909639941002155370410,114988363820762837567218544295926671303,8478221260739914243885264851308348901250690365705128587047876202440250234035840148806824425007048,568964344695389652982585849028665075600036370823228042786297864731714756430997088694983877203285051025353,1034939118742665312974275494544476184234703413782364329473617862752444840901736994364543051722,41945033339115337271063459120916427,69453588567981377485908089661917994199045655475856415212062549496134973414483142117290749619008022526,19427971081740079760092669771871073072506629827219682860766587144045109729324469168127]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 126308654918762682789620915500604168520173911107708767821514587966510647131915146723646080190487973801513328450142130513437529799594348671781824464042981615699196741942764772153932551834656642241212827607370867539384418795549746527811673458850192153974312469040287595150717499273982966293440467517300132366416367287992450585446422553860689811513173197629452713085930325917319219326889317759152703675102647437835516980877642781654189762882149450506965001329467625531532965152807044660847196998269559448426181421668427723576357179175783707200246621013077215908721006819581469646483491034367480557828959515911022868946624579541449398572094696465744576076206605855678025258540887317194171765682618680587381707398143648069888053332100790435812776907534152790678023285206213781873274048888379225891293183117911378024883989071732291341662445940173896212003726151912641936108934190206603915180123636013361979318347924561668971040711489057346840323907979582986996133106124068130467812182291524475859136276498867702713122172400833387081347639331626543190164202837263417436574241078628090607780793001021414702591115233830547023236110392626448784102571825990508823949087380027109772171864761730723682812099756934658197955793992688227817635169703653703925542932074930132063520824820414872938058365431738961595519383327165997589585376971776279263375051804120318671615271927536353214727316570994245824079814944352189716799573901097444676287252088111632468385392539814390732833283963371005298962594082338486299735963184257362727732637300234337283796259178052682979436738876860504382945737790844888218687260703206808584779850201096508072195311768557223248916677984730347125721185894491391905494155622563310966965761860345065830333834844128784125728936355435613098263470028411631402152883993223757831159368946333719629418424279734484606079928166570041823728560543617512213464706349770500407064522712182904370439475607529974843879275204279317803559712645864296458996484820735804694626792660057717822677249045838601110120229669004286070926696440653493028085874869120241840649674863994757669050001099790477695652982456951845756797546536703257475134091741084010464002581313891815329391161319784300842367070627253634490941618495141871692472388031112378538655028393368516558509354764752862424987626047308626862833941392910175703669488596976652582046269280899486158637674416006369697863481535292001255067007422813220034811653280505651325778180564831242772863860230095458142707478256660791592206926986003496446341104598855332536954895115583753214870056547221613498447725438532994547488326352494055370256737760971135104899880069143358646463861313073663371923216336507921399256944515840276457804351943589082070796047571862161036826305146387318954329138157124944588013129139244347007841506460649272600955287439651417371524909231259049420222242898337960191616470172579421373140844221236457572570917265786357762925596419237484155377484439013089447616432486501867872934830410206782730017531161683364776212220677344823604767763897181847816308112940567702387800642195602554665752919452170147877486983599793526583127756336421819557564770195420)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2562385146628598930376450988341396180068188605816068865557158900798221447503764118542224314880395437034780064366087743545,233962301555048275485426942496471558203,38182514110632894596992761082851005660008917480864623885913376021278349559066733171670291133529098725937691863100,4660951429520617016234467905621460651856557309675857407948410158847454781488741292689426484156446357005117501,568963797682459673606848263467247526729720327369884846363310194427436684403951764140429630372087133743166,38182514110632894596992761082851005660008806998999887478733511017431676105169714649737810059935049039551127463999,38182514110632894596992761082851005660008806998999887478733511017431676105169714487478533230721685647973117175872,568963797548903444367473503687100000832811550128903800074717701996936006317059873650694934772218601777217,70273907754914997984710562735026088627079604406655000834700418405788825097278079907071947979482048578,568963797548903444365773453496285194720722960759746841774930009640895562460308344737452122637058174986307,38182514110632894596992761082851005660008917480864623885913376021278349569958428018198714510930640502608241993796,8478221260739914243926879621107932043482945913910553773977467525574597364315256991837043973793861,568963797682467827718632438329032306377060942644379133442358667740611838251316904383542647869312373729350,8478221261735410656623405923937765989570185246903102307792603686075062866139484197881518001072199,8478221260740399933386540315426204094169014156907194554915585975033900197526339159302975273412680,38182514110632894596992761082851005660008806998999887478733511017431542278918457978805944980946719171580495243337,9321347339181299708061551873923422065904703497175657192944032408840076536500414953534048468191499966155434058,568963797548903444364559070510432208478583655966291187493702411968683444843680684480724519854385274136651,312791155594304672538564698790715438366792146935807094682236615322381937385251781388977835098278700123447447066355788,38182514110632894596992761082851005660008806998999887478733511017431899112621697927688634045289296408476731418701,79967838809712994360197269827388968568739095969053595061539057075976200325920841556258769873096225429633756145742,17354683228689393809223658017950654339159122481994959950783337170933510582946799592224843189202168225768770855518223272322957208501463119,78915691732630317074102782520027345580474790187142667759462190720729770682669496973587032721819849050675449276496,80719372436200620993121903618361556417499314384704257419920169946412589105704353019106222372470756103005222840401,9853439018090896117324451125288275929870521775476593923315132362002401852250370091897656515956706163919267922,9706655106667531540581358587988942365659541616169823931395926676281638788180707064181175328557658119979771987,9633263150955849252209812319339275583554051536516438935436323833421257256145875550322934734858134098010024020,9780047062379213828952904856638609147765031695823208927355529519142020320215538578039415922257182141949519957,9486479239532484675466719782039942019343071377209668943517118147700494192076212522606453547459086054070528086,9559871195244166963838266050689608801448561456863053939476720990560875724111044036464694141158610076040276055,4660951429520617016234467905621460651856557309675857407948410158847454779494899328727450649093894187950123097,38182514110632894596992761082851005660008806998999887077023525870936912654068776029125477447714748244963740461146,238303738990206596938876381960951488121144899650955421220237579391218135646972049208210009004730763282216882092463393226969163867,2107400926288140008289183659907794649946889320301397118316424669791448170376263378641447998072185402971921170823132293854993550780508,1191613656427159821394045201352074273954914450184309408981275558055960684876108998998081501212275657255006,38182514110632894596992761082851005660008806998999887077023525870936912654068776029125477447714748244963740461151,38182514110632894596992761082851005660008806998999889487577720811543154081182468870431782426650268293941120051296,69453588567981377485908089661917994199045655475856413385096190953378446916820301891358695385324431457,2562385146628543877435922012493540871100761267698131517422470999779508280092866022372868823946506318864737975589377517666,80118145535010519686782196585583486138491139652183727533019103457700343578941459645374463137570346138799190419555,9780047062379213828952904856638609147765031695823208927355529519142020320215538578039415922383291728951093348,1408686131779297358552104624546081465934991509179772936657453892157956394697738849039541152132812719582495103471051717569211743184997,38182514110632894596992761082851005660008806998999887478733511017431631503679317426232250159285140351250105215078,4660951429520617016244416131115688823637232280241084667673066646503239570997498177560456842828033380386449511,2562385146628543877435922012493540871100761267698131719636882352720952831791090256398894464569342969410584763276814559336,9761699073451293256860018289476192452238659175910264461982402109379010041027554827520753625807687380298213481,568963797548903444364559070510432208478583655966291187493702411968683444275674175538303473530046521649258,568963797548903444364559070510432208478582009658215738450707996290078896491078845846731464542600061626475,9101171472046152706334875215644293289552712685972583278049551933054788184803397470919373273000490502851766380,2562385146628543877435922012493540871100761267698131517422470999828605011371415788594672095659660158715176783200179562607,9706655106667531540581358587988942365659541616169823931395926676281638788180707064181175328683767706981345392,568963797548903444365773446085591483532486453651203801218903907031616543859312246212166746130617878030449,568963797548903444364559070510432208478582010059999355222912688114010364083267457414969212772513661167730,8478221260740399933386540315426204094169014156907194554915585975033900197526339159302975273412723,69453588567981377485908089661917994199045655475856417038939596159763458890000476139271016388740884597,69453588567981377485908089661917994199045655475856413385096190953378284657543471940071484468995663990,20991059121181031443955073126347086816057497043030561970576487654479732810772164387337341093974840989156966913996466474297463,69453588567981377485908089661917994199045655475856413385096190953378284657543472677995303807314143352,568963797548903444364559070510432208478583655966291187493702411968683444437933452367516836921624531937401,38182514110632894596992761082851005660008806998999886474348136624282687500302261555803992684725256353068857010298,2582562669242502914486982337703328486204084067445854973534865369143646154134213808624556160255244087483615518176011462780,312791155594304672538564698790715438366792146935807074934775807579453996314380037402118123611145125825431743750056061,568963797548903444364559070510432208478582009658215738450707996290078895842012023131903717817866654951551,9761699073451293256860018289476192452238659175910264461982402109379010041027554827520753625807687380298213504,2562385146628543877435922012493540871100761267698131517422470999779508279361936759631545568722853877116525511809987356801,312791155594304672538564698790715438366792147156689949243930263912323865079568448483621011461144144840462294935775362,9835091029162975545231564558125859234344149255563247674334212214454811462541052288210873516115422974614546563,20991059121181031443955073126347086816057436319806292493977818906376250185579108187978328685688363700494885847978739727706244,4660951429520617016234467905621460651856557309675857407978342444022905482854527599429659826726781633607870597,312791155594304672538564698790715438366792146935807069997859935226123776002476123342076318610979617784826824157669510,38182514110632894596992761082851005660008806998999887478733511017431676116061409090588325966328889178855017916551,38182514110632894596992761082851005660008806998999887478733511017066300706728683361037404758149818423941303216264,79967838809712994360197269827388968568739095969053595061612616861937718378729315183776499702355993403420047419529,38182514110632894596992761082851005660008806998999887076998999948664219366439935926534918477366971425130291505290,69453588567981377485908089661917994199045655475856413385096190953378852565012374924767174330350151819,69453588567981377485908089661917994199045655475856413385096190953377797879712984299981309734964799628,69453588567981377485908089661917994199045655524902265041859458998292280662939673321244418627791333517,9780047062379213828952904856638609147765031695823208927355529519231397529570101143137535321933393869754443918,4660951429520617016234467905621460651856557309675857407948410158847454779494250261904735821347169454543448209,69453588567981377486056335200249866904719177410444720345003063255503628367028737174284835317170153619,4660951429520617016234467905621460651856557309675857407948410158847454777500408268227361569269601095093692564,91052789640353611266249290468622297681726928251295672794809749366684909440180584012577946808141064341,568963797548903444365773431264204061156013439434117720106851701813058506657320049161595993117737284118678,413050571886818513557162718529514597202821022092936680412670961816,413050571886818513557162718540813684233815522578397679683660523673,3061200655156321280780366949498526475892878311262174470144285008086450229201483647235780829059407604630178979083714606152718372415642,69453588567981377485908089661917994199045655475856413385096190953378446996053301437067064802654922907,69453588567981377485908089661917994199045655475856413385096190953378528046458716350466438584653162653,38182514110632894596992761082851005660008806998999887478733511017431988331938706390047322881798699974824393025695,80118145535010519686782196585583486138491139652183727532896497820811564289459607563949761263811274474769482885281,3383758007943821058679191162821247123967361485023540096855537910655141,413056397454079719077049702492828018062422056277287609479435757740,36997412993724048609442018233657517,23594869066534795696382866990138938442050021574,2562385146628543877435922012493540871100761267698131638745523417510683285348884817500966070243551062244213048011053443276,23594858167529844208449983543747379276386773220,568963797548903444365773446087402170490059651641964884288884009213117997200379091465686744685780070934859,3383758007943821058679191162821247122506948765398105561993743347853645,50421212388527651338933676415667946378968065719044274387003805,233962301564954213651421260540050712991,13287710633652239928487092461347975130941300948774343913721145239932249081515369397401436706675969378169922492956888933058831605740380575865946352038,29089811794872737907766156112182815949189765754421501051037711368924638836738881890024092695319203981590628911782735753882033,20991059121181031443955073126347086816057436304983093390724861034817959762862956181088122923948117460877409298246000225397177,69453588567981377486152658837870732225619881867225034290004177297238593760670078091927277685774068167,4660951429520617016234467905621460651856543823120103329388201002269712305988941415118707341630977026230954440,4660951429520617016234467905621460651856543823120103329388201002269712305988941365597478107241149010645461449,4660951429520617016234467905621460651856543823120103329388201002269712305988941415118707341630981425351207370,8478221260739914243885264851308348901250690365705128587047874872887518013177594847256402091682251,69453588567981377485908089661917994199045655475856413385096190940085193363679160482779729412327844300,69453588567981377485908089661917994199045655475856413385096207294906615760566934976513216780945172941,4660951429520617016234467905621460651856557309675857407948410158936723098491154599117927396603557953822370254,3046560694211244281532255746369225512541897919301999210008069172334700242725980521473286745712793777967779172650179471823,568963797548903444364559070510432208478582009658215738450708085558386593415919417016296284492215150029264,5541661620029561675496107902962149660273822372440916678912011707772380140561804416870736772625784253173574097,4660951429520617016234467905621460651856543823120103329388201002269848420265262393974349819651919742284966354,69453588567981377485908089661917994199045655475856413385096201850388907324453310365391589910813714899,4660951429520617016234467905621460651856543823120103329388200636894302973263211864197499162560222112247818708,2562385146628543877435922012493540871100761269507604064206276721969757103829378243787643216030889417869780792955403086293,69453588567981377485908089661917994199045655475856413385096190942079197616639408577426857682811333078,69453588567981377485908089661917994199045655475856413385096201850388907324453311103315409251548113367,8478221260739914243885265513902972951964352903699565535171717510363618136119934638323569650674136,4660951429520617016234467905621460651856543823120103329388201002269712305988941415118707341630977025962519001,69453588567981377485908089661917994199045655475856413385096190942079197616639408577426857684421945818,568963797548903444364559070510432208478582009658215738450707996333627727810486783166695290997032297277915,568963797548903444364559070510432208478582009658215738450708130159874996310554427807281988853693197429212,69453588567981377485908089661917994199045655475856413385096190958694547563944811916796419834262956509,568963797548903444364559070510432208478582009658215738450708085558386593415919410971224356452917078763998,9688307117739610968488472020826525670133169096256879466022798170258476226997898669033408218408325732743883231,5376637732641228204229589028283186531913887056123405074018206598406789229842997879373858247049198296423541158263023315429,2991152096371856379651057461736,70273907754914997984710549165640631129087953206930194763621484756468719419783197973257130658366597611,16862137636799670282589045157950366210394735696717928468123402437723135062318989288771379824750051103350389007649942892473557679005948083242432827507953977810761678919144487638707871001087]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 838014255488776869402416615298457407075264902097323280182103959587851230994355059294260014249467402105105959221224968149579278634018428966788418944264452291300387952630506874098908039866463904724712995866042339772514214554792406278135650284753638306493772506378195908419133412355802644761404667364670560554212294907094514724297758022082555786476491401731081786002921658491716899502370162591388109999934765068601074719359424674752563805933208528899015160066251531423663532678066820661262919808182919450982881396538083505371765541257774533794596072159925449080433426139176164925714960671566654036309499425861400150308625287109501417150311285701370378086698817678180141396105844775905231608151566656336566559917695149372104082097772710716944842844818863022977047292174698923563608473566965827559056188016618059363264089517939038078040955978653423087434742799579798104262182197375688497555506409707336909847082662940721623200169132061559693734710269193288925230481348941458904810921453314400940766819799353865271543872943683351414901062669180902128872493512129561194475584066611968201043626113042587664211446030803305016856611518519108016583908881082594811536567674528575081519294999183734673231684779739569107356395574893499459222109447142410130121549226391767935640288505800105039733438378489418655614483385382716159786847117423448676198000827561566108393761704121663649243925109918685537216909249264898405287209145219558874989963501200248408539713438792013378884744261730989729979049178217970755963740450241156886639793583095286774409035472120578244254598374276484751342410033325712410324846669188150909023085414041007181128948349758698278784685427365871845575335463277961773656324738829460193658378612071112585015290248288388004189046934436036935897883957224159580955589771133574597991261145041385654994046832488418315422654455551622990627213387514523689966002275857709836601196535258795711243419632981022176440456584584485287320754332056561921624320340024551149511408020623907578719599459546132755840870567896713562915674688930746383615666504081654992549468144087464217302229175085561990571580278343658468773502057302653250746149156196369319270205178096626979819033238819886712331494316639004609213783334795550086122775286347770266407968520818272915281194701663074099047235266921763845427343562398045050051248856850277773795261689884767875837308961201076747910626739582050167175407710292576261305980744834550931487045706819784655801261551376563942403287949265916470416929237683380765481303099099305510276844827763613284225388003654658026548010232150834791858200253338926746819970052809990788314926860687554203566134569655847404463164433519943095684687709496600093490425288674093166664333654209410872729130730720368182675081509978564848245219061096346319407880878194678147928445486184972397915719273673589384318038501259926040340561809313409807825563504571656453502665535372987224774205279112341187096971236488996700040346963007903526454638508289479925794926876449965587601774185263070303547610093383485516511134042549448603359924510628371305248900165448851293480510055445257781006970453345187317135644548655091950273749574708596036493333982504898257284418796652153913698554038881585187107596833346067499566277535530042158007715955111399490914850365547083568726320416322023195319726463588660288277364725542946047907486169549470333165168797694980101013982682272)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [238303738223597468940420350871001828512699799249238263115854183023147401995800590122679849446085770501096666161050536484752435748,8478221260739914243915119487044767117385239485745243443604025548979320503246439701769846500993734,4660951429520617016234467905621460651856543823120103451993836794120061313344538099705155082804150809164622536,4697654129345215359223326967076634502213215239820050746499693029689714619903283171863287161151213106020592375,36997502142332281569483576286915445,568963797548903444364559114976404721029054291862379240358926007092970773290891435075863752847109468040070,568963797548903444364559070510432208478583655966291187493702411968683444275674175537565549710708203170695,3288119874385482498208415918984,8478221260739914243885265513902972951964352903699565535171717510363340832713365345290827725908875,3383758007943821058672614093133932264156825190587921735369326728424332,44998507617969988992305855566260653649629608177475924070083471,312791155594311392868219114787768088387230054420906843940082873632595391496374436822263239228649688847875241167399825,568963797548903444364619912313039284481582056672995212424550844093366776381519971041052387213589210049426,3046560694211244281532255746369228496602799891789936732216895646337857835927598372244154450352504401278758169733970897813,233962301555014424234258105368425573271,670513572578589374874064121514275883846184479217527704,4697654129345215404044088389609939079508913401212490659826858842188415972941192169120945812795045264891161498,4660951429520984187924476686548940440941426309372372739941176307893183396546031302835025664716232683222576027,4697654129345215395893955191326354683240811952049613985612263062547201475855113315478941417491273244834114460,4697654129345215404044088389609932747129033235483053433288616179568455247238905766902599904958419832141884317,4660951429520917422030829548999731201412157565754546769281054534526253770423659746943663466965176105945901982,4697654129345215404044088389609932749006308241810086783470869774107806170305607407332945047962626421015292831,568963797548948263137903085612308471942808952843779058799418367478212484289752497539654259511778603019168,568963797548923816219388645950594498705453986281288886882498254866840827705985426680280568028854784994209,4697654129345215395891468392900526004378494916446940407459010772629392704592997197105931456077230407636069282,20991059121181031443955073126347086816057436304983093390724882430193805408266383066728620317878340996985305989704141187951523,227076953324541765145806840435217375266828790152811471241639577038491335371685,4660951429520617016234467905621460651856543823120103451993836794120104872146203360313553960606603565487729574,5665069926916174502417629813810993629866601383,33103031854803417739423852861369256,69453588567981377486152658837870732225621087168849916501272797816298197728185523211885823037544704937,4660951429520617016253866243867795850868187160076042370936487641305241643848272802963299726507189329094355898,24957445384501127113340330881606049984757314088147090579801516698208196352411763235878687425640779826903310298342888268999611,568963797548903444366198479012702421482432654964109912501284343196919743191337712100268453827075033377742,26962259744218073771027931198575215020192410890122538134298245010197221494482635438729048403682614085493472155761049164502982928560804315308112682191604411814491317658338831359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 280198840943326951968406233755164162559998728055409867494660242687345044113050053691840503325295591992294487118901045988943353943844187145321617222618108288159267959829239616565093529832524907910195226873279038039241327198902163010950301804595702836829644703803631752987402426577099902057399702096859693877520600223066976351295586957082068789056647550774293728346676489127799108827526508253494320527365096807087804763705556240508987125541670226326424652321446234636158363676373532103383934333449542987290541622502776877581688400404731793408677524326572737522011711760567824709771190917838345978739185832489112439029005388044780138725386901393190536737530457936341685367005750835980045370044824779330986420293181529727187028780832243445191605933258721491269102030934302492741401054137069971856025477212834613951463078000996120412810065958424040240071739490952287717854349452697716807335132445272957872061829468906249661921351523478603094074812049169779256222874826851265913639476209135395574604773874851280895851085626035949339115201300189602386936854221539233456803955303911534028828233894315037402397016677274253563273752599589025406914625331949162934708410408304169667809841609307074164890102319898950821501962931602449771097993481506672349912546029913296520247841613116466725025069211981230329952642395007932941710929189681557637416559540475424954862103528495936674713534799086711197279449860834809059379203539921477723026939787834589675415857406512593422345601153382526763531834670406017203204693688034197033969182187235475769419966902047632003033279420779077030643251497674721910355906299843925109859252047513004225329004048452192152821963190660073091316812196101789851468561479139676620968203277227996114758683124664632239716907800580404565768800792101925561432579786207896016564666171546160473726409610933010506465664981078154920924967241102851388106807929818552255992053453344835119735933972583789342416543945216297095933516704181795447019148421343350237129549683539288213419012975049071891666586630709978877668269544844964092580987236688319820607243688125399822134300459602960587068314915287432100374410651996024555355850608179565094942320734854263867303362241034247636256913119541922265570048829495659276150708101108060750202757670551467716482338607508972782127357028169066201022476944005768184102998311079512331563316257271654448711974091959167011251948843891236235689523142152696104464938434016656246014349689403941271355998152078282431183233100763717948701565128951209005222711337514565448205048437560812822179904314954978909406975119138469340979500102930418446818249489557269660860806948291362273758066964689989884770009265781473880975328548253074452893455106911408247589233422081081154631224593990238170314578612520871030991771394123868584097555284445110028084445536468243466568546478382629652594141253284583503638611320980806085842869081242743690961387810114891779907565438832522986807717208589214041527693)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4697654129345215395893955191326326639512673322074766183246060954940657403505328763878717401636134915175197900,61329804872819853863666372702366102960718155464177046444856606308199085667324476041193944321894844078006600838385,3046560694211244281532255746369228496602799891789936732216895646068132628213068854748991779286037649610872015665473105146,4475635839124576076135114884000377186708526437895955180063256748338427,28559851264043388645290593988685053,31569215502033966341249685628413395366212183733719793299566399248610384133799070920009513590378754538494174583001519734500618,8478221260739914243909691732861767920724759595822961197923403518366939445790912030612690602929442,24169106809998040336692964818115450746493798487631950139044648933301739267348995448924448885170932267947296272737647694373034096039406885,233962301564917944548577176365174402343,413050571886818513557162718529514597202821022092936700203880262952,8478221260740521350192304423493136560538190626838494240610932489895057213860009883427227482303786,312791155594327070807907768125356043978209077784113665978008409701779393119480956667343079343851993856778534503165260,38182514110635628760730928726057574362398101371167473783419085638200276537910858928140126836031024573830041546102,4660951429520950776456411408743946389245645545364288095208805052601446235608778465801542488728763041291808159,3551002416366301014131610853537941400047578827443920435114465148529596800519984658360112655395443440338166192615580609952,254549849712586618508262621481215009330585434548743699352056994879722215144065282568375217552090610594504279682923170746954001844,4660951429520950776456411408743946389245645545364288095208805052601446232285302828147179773060766445565226472,3442249966074966965743165847229636957430812877210553244470541371918320463360497362512598567790644875554310564441469798152758246335153781291639908294051852315773532318576127]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1638988061689981420476287521918262871849572654275058399835097221352207247180462929031622136221962308811678594306533157403952085348082678448814363733646341755151277034214682388877988929333159858511673326714104797451650900292648334978470207103535376644727235427541837254485186223808037329587399033263284423374925135883137478127416456132100495412254284997337709939275702847031637628040521479468005465223179201160707848760532589011078553693369195851174195782619557389608343354941216004910177288403808978097819140812825021875372932458226334696167892937115002844256149714397211839862039797704805527321635310423185708157663840457577708926637059727329444454935071570511277717498027826451218220924412617981811611841784885508370660005667366401229519491993962107352190290735335326316852676804159254440424369085318254574059002782462800210523497124740301627169293828659230068321051319826020707786321865882067130823428752861462360181190514628693332801651787137314989514326941889826411911848150993960839457250881264441477709445231725041884722082718746475873733429527692736886149155109680598106909203339436555867069007443535438792140700728187129835146661931172407251596927803614041520992294613954078275321214556106010895450396960829456969365621620997520238572915750424691504139197762855149548870867834378558006593033262826633199160152826048692978169188043835365781824298920376327149087769901081761810233968445253422865494528979277467380507314848858752976921147106217003612696203128670052620586723152616435204197113639459781505670150726082079442682887066857263644669535702589772906059195856790410902739483124350229115970391198467594312943074837186236753453069918579546202215104018431641486995392579401905547627320676229722230122836238702178488197780171815919858657689565885686489827757006340502943963515917838445960185471065364957503750226027243016073806105464095351718663288261946152469564100229643834701349565344958694966714330430324754061178868766623125572119876379047224627933100983790875205180113395971864929397811623738788595637617905359228342138300246441984564276370000205104724526638471291658492655603525891340035467271363928350000260583967768112354926028062563643618715991468890786209430980545434405400017380323551917931129672818480946183929233176563939267906971030121156258725049381568970221776873039094661561681145123059779905734092433275866322743699889125425517964755079100357278566199929356347596889877081404882173979975845382722524444139098159890006580629342111112619783374303596476530683319680257653824675072220932380537012511145489897428447601956761726672627558523767384756679438083701413457134212170755572258806672756472178531629030089902150628099076271287568009052896340713931542099386357069202192174532994818669738687566366829421590620225307780662879734513265427820548744218858980481795553322598812)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [52914059406016782136732501589327221872038853167472152864386784253217786902391026185273230362567698152628106145424,52912628256158435574910453352375806013371233019116305904701799416836541640880390168949328964041744624375730122437,8478221260739914243891599218918437265189826629415353712321330083262735037253461122267470316547856,1408686131779297358552104624546081465934995585241261562758664722603700463081484991735104035908864183756075414071890058627603253800732,857891689842666994020986301547376076514789271096346628280080921860072371692967391500082613087451224321824,20991059121181031444051398009430628113435804600244950533834274977149109308669067804485361162147832079865397477758297320828708,2562385146628543877441117333719406997780811150372515038672809760921348739053248030819649469571100844185442603412949675990,38633489352893529549342411323896636886927083108267165336722910100398668478739400346110230546372651806814818643951,575683852328263663490748574195752097471461938444780786882682295149544901179829669322302420008467664318463]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 428306656478264743466919439555612146466854579079547608714705077764775540960915982435016467449892233839727780494005047989119112668909767757774392335097354697566871476008582193910974363716862809251232055044219654787447321737748624423878713066928590773116226512693381159141665142409238076995599872151063150981272133105016550064023329734707568317335535706853531761909274144845538704459079162140606813413411938985545372505702851514061802381609591596994896051167320366721889490259204500972309421563025332375233954010691456185016337328547671162439906134667175159178196760501968952260263802422602157881565606807466864878900701616679715981451954447553947619823368649515727057692194078104489731858711520930970369413294979314426896685413787914017651791567856238508040646295315818529449558487016095414463744498373285306217938260219978952325581820617935850301617059911621571073021253116610693232002308844464211802838134469350707984037657113504228426963099073633958355266019842441971740392687126461602194780162894114514673381990913474628547366463405266527441306625450194993731469805489970409762961568721653985734670439515141235192498903463679238787647144960205386122845551317963230681584295364869708745415321157001821486230397603307038960378748748050672876931849205825235781703897340199981666555080745829940456730150122140184838308029318474144545411559554791971474799534896690335052696418436054049549676985108756275311471693120327424499631690715978441751668022898138566974714230902756006100256680606858081833317616704396659303345036852050251460138519041084705300490383827264761751093078855984220369958323140650837081714363106104897717982818503015067575606332769032223886683330477632725444813835093246518859956736966548414717020734098080865876322352005179896536487679635275198497329599604726799293126110912285543321016653982092879419722187821132791373600995104799365847345656506872339059154195765403269822110334833957402913270014160129789988020808844833196714310331880123348705866964995031122310447658429393032592036992260729222895263374362703210490449877850005490265249208586718910746771568144777987908115045482303865293954628885113092393887633182087237611936816280079971187348575011310380823229535389922999921544057189803438715292090217707798798292343302229412236526624956178500882752117186032955936490966219439699314423175051902387626565780168091392173385803468097197103172903637537627130843877021406644909438436533110449527220882730637429632028656040176967465039105931054910936101984015879056192242266597282042470089568832304472140200154694940236354646505646259104828539518908358853879760594457469850864058141340741270176813538946589136683499293880975622589658113340300281072991320345567076427242759485372560236218349682625353947450929564112914291434659403703985522991179715325783045570668)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [133602099556340123725865844353060417576,8925191253242001990347982154870826,38182514110632894596992761082851005660008917480864623885913376027490935866868105292913100693380452472241954861235,8478221260739914243885264851308348901250690365705128587047876202440101681231125903173836530102564,19535199401576297254101765377101183926764350800605796339832020983352802351914118532655175762634533810678610499443690713655340390727561512,38133128897534620452414878149980459,69453588567981377486056319819625285151027470807697805950670256669996780682643485296353145372404724091,2562385146628543877446859501099049511308103478244090398362402907535746609764866687927075242875442538834526690948268798350,10889902880567760241019639270009961622577900771159212906532944207185820473463201588460178042315697636304636805424176580800530965837379213695578649002,2562385146628543877446860001765825846750762733475208586994539979879617689138080444190507778874370353344302065294556377545,171958756320715009589613995085542633399842072827858296224952024779318942008469983843764204929071342914030385739446144144939004415]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 785067478290686850040467003074160051166631156044735251857653824496263322280453360793401608759317468704389366366516084471751445673555817334222798085379576324196308126297797824249491782632978736951092958647833738551256433539208042456559423242840055622443030036965267527592407924010925307413143048907468813063700067190032260130672693743438013629456934731050666628583622004388505798286216898248336506946875075971953820550831588273061949333279697611432497092764434612263853576411992589807550017815021699300052269048649669698343405723842569882169966165143738710264930477387818528048053417523689809286357286843761169121443151390991699510702419122361756642320946020915983934138557993107698509646583086285501757459239408184990993362204452676987705073727287365846500199939380835661478611058285759159728717352003693939034999331742754230836646977912918596379295411964613810005182881392796419134855060288315078185076333241726788436620854406613486293410370107682112199807762854517517992854793693129032551521079653093859898113803624102712134654673751957055264629408014700539346381755583324232342099922983891974693976739433227228250911730735935202315276816186539345978934536891796268095264179077679856771684874134969541919583539435671605678729523235760230170843871507295016486151222605502634389092584472774371672546169290393048118270934912226660637790945997490822988828764950407082458612522540184784509534820536730959287216238661835037886572202235372955325995774379923749745039941992537704734729575361381124501228460827223765458278295374724515497454094620623797191249283167887008676599523032318574302203112551475138266659477963809215122814157459279315637012240070411478150777752425552731446148938408972635322362044150598117134264938820903105186202333104123353637589914685379353878085034370074702302208540161624145810194512195435596143974427504511160905450208369361544006789811580492899389689884063507865400147534305706748445228735986467467448906486104770820334847477058021364781244451780473606007208083186804468081033550869083681559813071747839463189933987979621038615906155119423630045035853472599890901678864207128089697180949625426844677205807791095760988686441001580026646914322245747224423616034144349390308380396488174970637138777633052712495437890043380155540968695750006409166768081151086690777365509418490260165946190518020325605598349953988176033713608724862958501857410501587488978417944543796090419712055074601241178266834059586005147554351547471681427750773272102260345061490123845692768028485097435099061180609017713189185291700905497487185939866732833798699347745782951362844026988697416334691562928005455916804073240286807318829880407836215650543743588764917623978976905685233202843497168957379722514751463815413188890587186298821274452430287039218733107823626003503238472400478757697922387525887780729746902269884)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2562385146628598930376450988341396180068166371019843299774947851296022586585703192970149037911684734107280071591154791154,1034939118742665312974275494544476184234703413782364329473617537986303174617934156228697633541,69453588567981377485915516639775303281443122152465235891668804210616061570009762089882136644805571339,568963797548903444364559070510432208478582009658215738450708130159876990477165700087732829788937356686094,61329804872819853863666373197867939044836341010798438652676647425302826106591176315656101230767355345772036076304,8478221260739914243885264851308348901250690365705128587047876202440032351751156554027277389771542,104723106670247435793577429388107431215184237194378250522470815656747115685176683532724928355133141783,50421212388527650580708339664247357638461275723401028459148056,1802583365057166528735990625049,30994037522091017821628407082890011,433460250674449904229666433862662602861537140892600777971317140822724217523747164635658326677423235883560409734689564,2562385146628543877435922012493540871100761267698131517422470999779508279361936759633539329557175021673858766246705738671,1034939118742665312974275494544476184234703414513204470900587126587192088820641853305306330042,69453588567981377486234214464960813744209201109626074115357956449500073429418708241904268251064546235,69453588567981377486174890919004296935141207496346702368312005134294396818290296148038092401015894973,568963797548903444367109149520095499113845195384191680324929587058400210217695727654729930264869817398207,561516770812731961669573489399584176287092167316658150918832529044946733216467131051143851256099396543929455088874432,69453588567987345547248179221779209724125206659763254054640226589507519253668270414128144783755031489,69453588567984361850685608437935137165196450302551881364683850301692043250951443707398095799318590402,568963797548903444366987717892943968670439715199761732033928362261939427729189769878226052147704724829123,561516770812731963036705349377830660795460755417735547243479527047865264739414145406873798270808220595310622331220933,4599945386497900229997145991806971468875347955964955424134399537087861165184766543132646136314580202982835367393997468615,4697654129345215404044088389609910131155077604704866110812336354207591796919571238047799060580625088440808392,4660951429520917422030829548762563670925784886064702940435509264050172758889895256509925636800278743681709002,69453588567981377486234212655709419411143647616329433354609396242156563028784895125379518127421895627,4697654129345215404044088389609925509791929435762070803833782820570353559339409643435210551041001139403338700,4697654129345215395891468392900497056135087061487964879043444378445000935810675188743527066842317403736617933,561516770812731962216486327584201067998357219515675094130793372098193060142376996060382209060205906694538615136039886,1073215695270545641097640075176072603058862199205050484080075913917342873791900584018826880837722130191140503971060728986334589981736104840246229,1089500885405517821086594610134,312791155594304672539198929952392729295921098208892502218856446042727841074889559400274476743884844388838689504080871,233962301564954213651187066761820812265,1073216439553399319799095997686114505762780032284571267900028618026136078604998867481144768063502401998780813542062107287635023538983322544878582,15991860620635130980229599759056368649414929610807232572847065707733225499234612767601013765919052085045282946735847877780524002908943359]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 161195546277000441662332646180604615117322896149935252768376026836536793196359869527518332280095224166813981984472429104618826131377320195363420305860073734580019372450823563076117808366612457186277259048299388321008274377353861257626656761388401313458634003545807787079278026568957018590642957843024629540133714363292407836829922107447158003722408226491422938675652431084825182072855116566037209365279217463598128289983445308211403014010305747701861773020796689436910176036443245657091063845325153496770807706284194214213770583837659620104510516221393330921197183523636600945677168482925732448454498388138319850247939824167837771321666659824890128565986669701338717090379361849622018660338502599784750654610619224788661533099817553416145655069974240888774445272078773571055730790974638247028760972148838473547634681662127968032573391939378581109028960899821895430326144308385564666322595594761925875590428327032652297518871117540137525874410879349675173113110698309820299634313753173554668080444926681697944192818854886638015199165873667515883423488449276455861291108611745988933886272879623197033428611261447154443267342287372438924826529751371565770454844808110009475541367460291449530539915874483804400535314026529287051901529184762229815134400441831608452836375024915829962051209790321169460358671900683059814604474887913713724813151875838812375775269084437021684915917034742423350358455384079101794801164318458391390218678893973054548094385911140522624211840770372933360400372081557232207880793830817748870826113126625311392157788358556449772338230434127081289541126239240894759137135262794251383604844084079589885010438435929797978024287756000315173036304899116475600742198784649777334993658270429086375899354504412152638679977839463904943062352641748225818478807767548199216225998164786572666024999076316799681457101552535260807392695292692089933172199771247996559365708195094409061518455161005310274564961185686249586227774560556506153714280176230297586992401167925523389524517420219922220430337116531221902135422093568642966535000864850940339733790403586396792243521867870777361686552305008691721713526717833685885852966570120803385457849485353738663356859245316910585626074241763009192603411530791700291009903426190205573695600611409053147719759756922126781789753960014623045904526652852152646192523222313353893024971972689090040404909677047035773797604557677420267283591928451400690187875078748007755088541799497325759405249379712790529921670052534341558466663534285121565451707273477093215847461323069246266333429414668739795236891475118490513634799869155939853447618722935848789441834411556338558737897162963563317871653546273986858949407970205025745423684301888418946267397203166281947784069076117809236663058478876492096978715549625751591023333328681676486839851911219069717270486428954482212971794404984926206638307105298850651872334552120569076458361085405359330799963747961827987556517475119572982451304156932889)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [126335341643391761837680114080136252958337819065230020687697453359005577960032349813061117]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 510 s18 13312 (Replay.Compact.unpack 510 13312 1407981112019065556076398010948883438452731369239452887857955098583398030076667156143482049797180054104303993019078443256979039955104147198641072631290265705269837777709233719223576440622135191394701856442404941275015331928784412564021418917722160697548068338100978239235120061154584690541792467086470046575666728744180385296522630902614902084694899489638304909937635815499194832324309213771758578589167862455499126480528665902998649061584925197451983323589820506932379174240653948181744518841594579623164976372889160369829054577457420689086702951399556242678297653718432996352850945193843604125094531488663040658528156063947658614551864736884101288355898370897679200172588242342111287742748142497248502996333530622099870739219420093569020626116272217140043809260900965328630197384084287288084474574339223900621998512764778022445584282354962774276443128881578715703230170140793101114756179371227479072164297389526088467240862480576180183238310738069431861297500983043387262464235781746877119931428700081894969234239357677969149290793140107822246241131238687186494282248999024130129541873583761099149828648495177503769927057231907906987280528432445385584227101071543692869593066243104164837319307957141744611231432701609654550876580764972273232154560993916979088051116124772736308247734146985491215033256551228436656889938958249690359700593837999167857213917043784711433312397438823980717211270560609502260984882801421270731213352013006537473627038827574522140915709126205268816259399325386785312804406354556937324266356646875073840602749182552143908873491050241873610766857163904100585122364269307102543038027323706640392701768224007227708808278591893583213064161778017584357614796627143260076907458258650038812261411434564966403023145257060710856391759228296383581636577076813118352308541510199158977700559625918320807126013264541482489488099817904715188770214675208896410175988971124287681557025838969220792201825385886475176088271986926752368575939662242998024286155300459525543939155653095804529325031673279805418337887119832622328971799445012621233830156228700035458177838862888517246733083219113046287092769211952479242780347572832913476217742608184446001627841959773791567709460901721551087638459083603684613212549281761413984833043083391109767632055164815144226974113186530492938649142193582058451100995268889517233476845689769014969951864930276156825627250773735221701155844559367520502373639841206888527906888656314946080006167085925140343248011588490131519244680064795031854054891636870438652838273466816594839938949089010514286917121137976477226133162540703058585900744675773003874099592662215426623164729457053285852038391774070405982210764714031691179682405077826126529764254388721108509937204357457086426039843008312954581956866406643883330230906675323953949859357665640612868)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059034764256735894276253376620930056349467769190137591683618697319284744 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13821
  rw [show get s19 13821 = 32570059034764256735894276253376620930056349467769190137591683618697319284744 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059034764256735894276253376620930056349467769190137591683618697319284744)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059034764256735894276253376620930056349467769190137591683618697319284744 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059034764256735894276253376620930056349467769190137591683618697319284744 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b38,b48,b49,b60,b61,b63,b65,b72,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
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
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b38 b48 b49 b60 b61 b63 b65 b72 b76 b77 b86 b112 b113 b120 b125 b127
