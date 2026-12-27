import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43433863553039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 18143082831885)) (.fork (leaf 79715733987337) (.fork (leaf 79716807745551) (leaf 79716807745545))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 64327134912533)) (.fork (leaf 4342037) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 48934106112023) (leaf 4325655)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31338296188951) (leaf 31338296188949)) (.fork (leaf 48930482233365) (leaf 48932092846101))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 18144022454287) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4260129) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95110776053797) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 25841409253391)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96214716899367) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))) (.fork (.fork (leaf 4210995) (leaf 99513654485029)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 35737953558581)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 34638576115739) (leaf 35738222026797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 48933703852101))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)) (.fork (leaf 69826438225999) (leaf 4211023))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62128917192777) (leaf 62127843385361)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 66528305946709) (leaf 4342101))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (leaf 4211031))) (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526426767385) (leaf 51133398278171)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932)) (.fork (leaf 861672761804897222335639683100) (leaf 4342109))) (.fork (.fork (leaf 69825364418639) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 124802288148579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328209031205) (.fork (leaf 881482221023039860632889884708) (leaf 4391269))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 62129454227529)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (.fork (leaf 67627415068771) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 64329148440629))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260759)) (.fork (leaf 69826975031351) (leaf 70927023808631))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227967) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926621089857) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 77524764762243) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4456841)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437788683649038) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 118209782145159) (leaf 1015176725534081272640691126410)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072)) (.fork (leaf 141302345244833) (.fork (leaf 4538785) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413499013)) (.fork (leaf 100617059360903) (leaf 105015642808487))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4506029))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 102816619585587) (leaf 133602945163315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 101717107957911)) (.fork (leaf 135802505322675) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 136902151184567)) (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344))) (.fork (.fork (leaf 4473273) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 106115557138605) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 105015911309487)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 1109271653573446052925511303232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4473285) (leaf 118211393151111))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (leaf 4407759))) (.fork (.fork (leaf 4506063) (leaf 123709085573325)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573265) (leaf 123709085556937)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 134704738771141) (leaf 117111210025045))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301))) (.fork (.fork (leaf 135804653068499) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 123710025179351) (leaf 4407767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 136904298930389))) (.fork (.fork (leaf 136904298930377) (leaf 141303956119769)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4473315) (leaf 4588003))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 135805726941411)) (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 4473321) (leaf 130307900334283)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 130307900154029) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902751813742) (leaf 4506095))))) (.fork (.fork (.fork (leaf 4588015) (leaf 4530727)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344083) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 141303956299961) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686305) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 117110001541171) (.fork (leaf 100617461096501) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 11677319179) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 13690830859) (leaf 13825064971)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 16643981323)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10201751576)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 12885426211)) (.fork (leaf 13690830883) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 117660629778496) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13690830915)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555))))) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (leaf 2629643))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285003)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4169867))))) (.fork (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 24764350480) (leaf 25301221392))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 32280543248) (.fork (leaf 34159591440) (leaf 2433171)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 47 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2744467) (leaf 3022995))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3530899) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (leaf 3940499))) (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 20737884184)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22482714648) (leaf 24764416024))) (.fork (.fork (leaf 25301286936) (leaf 26911899672)) (.fork (leaf 28925165592) (.fork (leaf 30133125144) (leaf 30938431512))))) (.fork (.fork (.fork (leaf 32280608792) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2629667)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3022883)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))) (.fork (.fork (.fork (leaf 3940387) (leaf 4169891)) (.fork (leaf 18322145326) (leaf 19932758062))) (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 19932823606)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080307254) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 32280854582) (.fork (leaf 34159902774) (leaf 18859163712))))) (.fork (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23019913280))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 30133452864) (leaf 30938759232)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 34159984704)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2744387) (leaf 3022915)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3530947)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 4137027) (leaf 4169795))) (.fork (.fork (leaf 4169923) (leaf 18322391116)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 21543616588))))) (.fork (.fork (.fork (leaf 22080487500) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 26912325708))) (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 34160083020) (.fork (leaf 18322407502) (leaf 19933020238)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335673422) (leaf 22080503886)) (.fork (leaf 22885810254) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214))))) (.fork (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 28925657172) (leaf 30133616724)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 41 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19933364344) (leaf 20738670712))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 23020372088) (.fork (leaf 24765202552) (leaf 26912686200)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 42 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 22886187132) (leaf 23020404860)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 18143082831885)) (.fork (leaf 79715733987337) (.fork (leaf 79716807745551) (leaf 79716807745545))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 64327134912533)) (.fork (leaf 4342037) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 48934106112023) (leaf 4325655)))))) (.fork (.fork (.fork (.fork (leaf 31338296188951) (leaf 31338296188949)) (.fork (leaf 48930482233365) (leaf 48932092846101))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 18144022454287) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4260129) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95110776053797) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 25841409253391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 96214716899367) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))) (.fork (.fork (leaf 4210995) (leaf 99513654485029)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 35737953558581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 34638576115739) (leaf 35738222026797)))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 48933703852101))))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 62129856716879)) (.fork (leaf 69826438225999) (leaf 4211023))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62128917192777) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 63227757764691)) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 66528305946709) (leaf 4342101))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (leaf 4211031))) (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526426767385) (leaf 51133398278171)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932)) (.fork (leaf 861672761804897222335639683100) (leaf 4342109))) (.fork (.fork (leaf 69825364418639) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 124802288148579)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328209031205) (.fork (leaf 881482221023039860632889884708) (leaf 4391269))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 62129454227529)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (.fork (leaf 67627415068771) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 64329148440629))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260759)) (.fork (leaf 69826975031351) (leaf 70927023808631))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227967) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926621089857) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4440451) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 77524764762243) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4456841)))))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437788683649038) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 118209782145159) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072)) (.fork (leaf 141302345244833) (.fork (leaf 4538785) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413499013)) (.fork (leaf 100617059360903) (leaf 105015642808487))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4506029))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 102816619585587) (leaf 133602945163315))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 101717107957911)) (.fork (leaf 135802505322675) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 136902151184567)) (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344))) (.fork (.fork (leaf 4473273) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 106115557138605) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 105015911309487)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 1109271653573446052925511303232))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4473285) (leaf 118211393151111))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (leaf 4407759))) (.fork (.fork (leaf 4506063) (leaf 123709085573325)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573265) (leaf 123709085556937)))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 134704738771141) (leaf 117111210025045))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301))) (.fork (.fork (leaf 135804653068499) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 123710025179351) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 136904298930389))) (.fork (.fork (leaf 136904298930377) (leaf 141303956119769)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 4588001) (leaf 129207986053219)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4473315) (leaf 4588003))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 135805726941411)) (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 4473321) (leaf 130307900334283)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 130307900154029) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534459014884902751813742) (leaf 4506095))))) (.fork (.fork (.fork (leaf 4588015) (leaf 4530727)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344083) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141303956300021)) (.fork (leaf 141303956299961) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686305) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 117110001541171) (.fork (leaf 100617461096501) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 11677319179) (leaf 12214255627)) (.fork (leaf 12885426187) (.fork (leaf 13690830859) (leaf 13825064971)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 16643981323)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10201751576)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 12885426211)) (.fork (leaf 13690830883) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 12080144436) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816)))))) (.fork (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 117660629778496) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13690830915)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555))))) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (leaf 2629643))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285003)))))) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4169867))))) (.fork (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 24764350480) (leaf 25301221392))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 32280543248) (.fork (leaf 34159591440) (leaf 2433171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2744467) (leaf 3022995))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3530899) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (leaf 3940499))) (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 20737884184)))))) (.fork (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22482714648) (leaf 24764416024))) (.fork (.fork (leaf 25301286936) (leaf 26911899672)) (.fork (leaf 28925165592) (.fork (leaf 30133125144) (leaf 30938431512))))) (.fork (.fork (.fork (leaf 32280608792) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059)))) (.fork (.fork (leaf 2433187) (leaf 2629667)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3022883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))) (.fork (.fork (.fork (leaf 3940387) (leaf 4169891)) (.fork (leaf 18322145326) (leaf 19932758062))) (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 30133305390)))))) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 19932823606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080307254) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 32280854582) (.fork (leaf 34159902774) (leaf 18859163712))))) (.fork (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23019913280))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 30133452864) (leaf 30938759232)))))) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 34159984704)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2744387) (leaf 3022915)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3530947)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3940419)) (.fork (leaf 4137027) (leaf 4169795))) (.fork (.fork (leaf 4169923) (leaf 18322391116)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 21543616588))))) (.fork (.fork (.fork (leaf 22080487500) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 26912325708))) (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 34160083020) (.fork (leaf 18322407502) (leaf 19933020238)))))) (.fork (.fork (.fork (.fork (leaf 20335673422) (leaf 22080503886)) (.fork (leaf 22885810254) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214))))) (.fork (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 28925657172) (leaf 30133616724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19933364344) (leaf 20738670712))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 23020372088) (.fork (leaf 24765202552) (leaf 26912686200)))))) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 22886187132) (leaf 23020404860)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [29856974738307892275596510602104833,29856945013238511299420266272559110,244597423605448176702958263867608043532,244597423605448176703030374238472605710,29858083935002714665165517558812689,36348583872420101510567642270797844,15659842670925289361162544214577174,337644439144631823594504201035474407449,3644649027684030516660369002522,186104251986542214890497141950568992795,186104251986539797038821883895200616476,204715715923834479875035254791665913887,22717804197570936019325552790081573,43567507215594198805125342282715182,38944762041267400733681391961641012,227315350190570389196951895310477332533,180786690887057399296261342489443831863,4536095224758256227553485590584,32886730854116157514563312765433374896712696565820,334986226631124635566015799560618381373,43567269502090665129625028923592767,186104251986542214742670987781759832129,4753999269073820604872522731587,3169205089899514502266808700996,139864739909,140940972103,145237708872,110339657802,3644650234838908657026756776011,159524073467490538805740492614337564748,337644439194149424428049649083057311823,3644650234838908665822849798224,337644682622678749505226878858565652562,24989711405599679413259709092335700,147387617365,42269670743487100654289191162679383,310727143257405572244050008,29856974738307892383682901658996825,2951377208353343733151826251866,149531234395,146314006626,139865002083,136650199141,20122051957483014270628282619662439,212692057483959033993285391561339703400,170159033773666788687159109982517727338,272040336582231908244263019,334985983202574757716887362800646361196,3644632100508856551023087980655,15578396065443909484708332898619505,3723878398533872701730916634740,310722420152270789985177718,232140323415797669238149240,22433889070751412424836,212692057929625910616795628322530791566,6154882267793533346930356730734165266135311712500276596881,90620818487136702310552366651074395621606858985670,3169281252668872079474821173447,196739374274607258476056057037340283105,25962752021863400093065534578921700,196739374274607258476056057037340840165,36348613611995264012430942070116584,196739374274607258476200181022851895627,1644360053834124851057981014944967000494416,196739374185455023761037313553412002130,24016036828635119678110564402598229,265862232723678548598829126245079847255,20528264717921630841987060077302109,204715715834702797636837746145349112160,196739374353883778023159022993400926573,64679164424513175512436960870360372022714056348014,1611688954707015909566456712245478370316655,209004190203027195483829063202642501465242642108880671530757198220,408119884370678207590023876272996296905499724293219396027882410383,265862476172014914599720371987679810013,1897364675962796505855392374257448068451725917169363819572890675861296964096496123,10740498082300887510093849847527964164731561837290788917759]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 252286360348050617932106317824877940327034916587154713222381219948016821543053229160042317201253056147875505296016800726986519304012822611301806325719657900651578698388522639387053596724745820061287182951254071305028381885149632302400616594435638172871241767215066563808628229796390535665612257885813115291140527214915291756919402132103383212358039667920815875527766415054875793510378248877419304575891983020174263870279470169011581885935916526283649481651887691639506650036248509102856967538727940660718310032758549626044698573206391472637206725901292643010681823941903842662060256010038782700312462081790853613775930864390710204869190684009748483213070557974541542452001510339577758907749805987569166508722208653898263456841706693373128260939579218947195064112358648773979188839109071771641182338600952845650118476744192051279961261712204868100404244928368724505213301344671843535205819904676865104240437108649473701776119928230218602941959441680867642554625674781199869540640128182948980126151551461066190494317389355590757415662448382707194666273843295442166229026365044686232454052305188003371060250984606874426879896285620200976534256233957564175043311069422260343015126167592222023182230111700331822438002326530688230772574516725302262821521759658649572377074026353315549192499934173552196056916956210711180122697022151918558205161189401563057923300481395406430098736801509046306954464884102441692609709554614553788339175211478002713366345027054322107122715706882724706377133273888508801329874593023509654762112158138810898536037009427930654330096499181988621016115949935924398638645569421016277404500581408639273146698117697196080950034640064602043817039223529764087169926162096476109975558225401078093141696512140735462163896602886474172012619924135533006325557058224017644480943288159984251787944942275941277074989099596316070850161805756246660000191180893250195708947271199951649188601532798561822744754438817248781533507555973459913055495548007015965202379438843848656185105069682326879209480901082742543701735228134291211487818801337240410153239969951369512875763040877950921576762922005980349132284750657250323911209618887408557846587269135211127554719970226988589148075785362658258586369246210764979183281239511169017366523120003005173597825851229570358204673212924041410217822552975479186969438878325186408061423463055826142482089919075074322402795813424072297763192120642562556623379671903275741367785174567662804672704076191318455631307198122821402170758683799355928355033287924627211391728589678338760553725882790581932793973292761471274719783268353421679396717995806015988267961839946503392452277241008503212431346682381687660790341151516349183668046585163327898743460594293875017983650254063536932714009259596540322935761816235949271660521261590684872986862894155346743708263230837849487682391224423756545640697639642105875774955002842896950990955341299148670407337037675683829780060894147344903281496624734620826091944468090601098749159052463828589096833755738030036007608510849204238412685903434851779623901654269721309124790055419382599270277882216626053787736338103363661189433341732435482083150042385715966059993168530555339541674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264542,24989711368122979023220606944547360,751328401830199965595201289394025873053751355124290081,43242750948432238402841872903016995,29856964834787577992554311409111591,29856964834787577560193353213317673,29858083935000943687662457752916565,244588337056218253521560514062843417174,28291976046102955782763693347179109372394717640040139870188214767089978415081353155162,28291976046102955782760402338064466960310407701675025169178249295358711255354655937115,3723878398533908730527130325598,204715715329584574506237204186199102049,265862476172014914599720371986606068322,297767842154862020708585894520412967529,1644360053834124907879560590187592115753579,265862395022569459364472591800288678508,2911758290802637286683556647533,2003742094175831478059071972453712238383730,22717804197572706780649241734025843,148459852405,37321971159045143031472553543996023,29856945013238511299404873109770872,1022703971083973888448480481873690444353882262336476235125026390586387988733932455260084015738,34887626399937359663776897543148156,38944762046103104066176506045403774,337644439194159096572332202881644892799,244597424051106590845695162835050861185,34887794776707811614253449079100035,244597423595537402833829644264231375492,25962752089563983807211123655053958,41657524977320113908159717963498964063937754141322,3961659608259324773984574608013,42594189297145527381072347183256207,196739373799214103693486118175708025489,212692057483966287548203083734434747027,212692057454238801643915383324452229784,11106996269626630678731362891016902063950140061,4127983483030738782165203217333846453710653343761218254295362442798419850860728990,44542568424457712653901311507501728,914780032049367663205597321200357838721700,212692057454248473050364196373801210534,305891440483350203073303207,1860287684378030454751428731194505246113328769479338800554824523181275880939066030,41945152189828673927506035142103727,27099339509208760423651869536490161,334986226591504507170974256626002563762,24016036850396227171037260188619444,3268289863133308068728265839285,914780033428878536263248119037070944768695,218009618434841479800169116966624727738,200727545010068633427437175704557556412,1306785320689875532958234879592049737994942,4068697933341232890108334873009398244889779111612410285507160159786368328485081792,305741587804222453912633502745214980803,10705185347091784963779312279286613786634228423,4476666848432088471460024292040,1383005856507937219655295756560047774142849795557298901,1481023850745307100354381416227056807842518,156866754083247740392089544685880349401,2674044785497858175912212894426,24502874146735860711267074377716443,29856945022911245589494672979956445,244597423595537402833757533893366813410,904041075565377960457624274094220849208906528489476848,196739374353872897248060642359234532082,3987180302518485829282710435822711230323986520422227419729757816045370453987201779,38944454997077333451023074685096848,2613518133952983168047357333209369925129105,380176407275923842260080016913644009504578146004177810,180786690877146625427060612515202601875,11770763109537469230312011241689657960108303292576022664101,134470283181828374355261384539073572209962262991832,370273279552281480018854853918247093706985125272908417168438301657,32453915510862602248077773164024795,25962752096817538833002882751960030,42350324925871564904188193846432735,42674843479529991630971349867008992,42837340469862738669863241236419556,42999599746691952033254819246707685,43486615319706200879726026239841255,3987180302518162288530140899563281957761077042407799328423382020644797485218567144,4135394176741927018672311760374402479813262622779819250393887728174926291157685225,4076108627052421126615443416049954270992388390631011281605685445162874768782037994,4090930014475121140382230038390495595760516426682641365109111811316460618144584683,4135394176742250559424881296633831752376172100794247341700263523575499259926320108,4105751401897497613396447124471607647965734984719843357306162382069473498738496493,45434994447018386152554990564086766,138791064559,138792375280,138791195633,138790015986,138790802419,138791850996,138791982069,138792113142,41944676733798531495709248820712439,41944914447302065171209562179834872,5120248157181329974775091893241,139867362298,139863430139,139867100156,42269195287456958222492404841288701,145239020542,145236399103]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 72191395053659263371829302052464382336786536593162608456288164773167632150278734601379019624973983691477698846938552819876973983446502859634368378674500369786459994087708243425038542597380547666359718709712366247576831821800573382248820695380869938495137690060408510447047908087423238174009672840168077914555655982966018781987318670316888057944089487054811092270503484726195495413347329916480716117929942108392376257873453760026162559489410669643178892401965035487649929452607262209149339335823641523279722207734325709977859297917505760157499671893499373610691940273545831544296357140752227610069544829856279850282539214659967356577729300521948214481806902136554243677764723068057612098617055091870468518368961700194358958218850104156891995815266387954816759627149842609169647159353580998721265935511891426053223853997005258675667347038881005357159293665931471392284781811238878995084716977480837812204012808190716656882115099533314350123024360052854012091071637396734160734560047753004531103354965518827266304871369251371965705855345394723978673590022907630332693510752687030614171393743530131569323900287863439786649192428527150870094377050434223264658912754912074260174275133165928795833605426776323781364010499668392348628898955799180231498200341779691476564403831304281514713507715584939589100739335567042064747474991714549153037955474092456985433877689050298099826289155568580188097053740419316994541406331390655003021093645738133339747187292551916580874069313509826216021636701971391873936673761865107760672045675664054205573309176999667535576835276474397219513525704572634841769768624420638182870245682028382427819783303366432313301202161793981911669515615924079130145010826485259049705516534334307836666990082326014293184686530315972978314787917250904509216209738713814082013232547484298516980141610501346446467927048730985870013314201297394563664982760227797830485281564351904943519806925600764048765243343210368434087357998366119313294645432690122805348472529650772280540419556664536063935187834689201445891477604801484543131547435397066346990379051377936445896709243094861554480467401163396606363820939001212053703226803020730235813551096150227355343059343106380136964282291831717942255603244331218712025880880531733995250530814910199682491633389981989888515737942287251988860576416842654632299600092285090120998119717453501752648665323385202275311484667517147268202277538162753637019940845952329309273956971454659604641083640796935368904499316562760243217256959651567755351965203981862107548725623916891010090436320456821174661080020774638152235373815640066402897813795818638561627518444678532604973938849640471769780298577770834042667541233014886945661286814095081537047251022565763186510563265302782378726129032784385026028252258453690869794504457503751382998826060477036912052741768686953378911338558740180888311855120355799517695351883458229899075584971458049609988036194031727079764143679135922004442175613996308663710853552886081838120261771595941364671495871646611482393213827274042590587724922132300612404215560341249302202439959245495781005293397796486456631910508326120462188457059172507720722346921793846699799058055159418213038395385216885446984222507501815520283579368846559906515393679929893417239411057539431571514981248866788198144355382755458438041344183565115871471904249438684987347304451384)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [145236661248,145238234114,145238627331,145238758404,145238889477,145239282694,4009412383651726998051466528684950036068904879463602316718957876774316806109434887,4009412383652050538804036064944379308631814357478030408025333672174889774878069768,146312369161,146312434698,140937827340,140938351629,140939400206,42593713841115384949275560861864975,142012093456,142013142033,142014452754,42918232394773811676058716882441235,143085310996,143086883861,143085048854,143085179928,143085573145,143086752794,143087277083,143087539228,43242988661935772078342186262139933,144159052830,144158790687,144159577120,144160363553,147385390114,147386438691,147385914404,147383948325,147385521190,147386373159,147387094056,148457952297,148459983915,148459918380,148461032493,4098340708185985836136769045171622349300216227686814269901261301292394089672905774,149531694127,149534315568,149532218417,4127983483031062322917772753593275726273562821775646345601738238198992819629364274,150607008819,150605435956,4157626257875491728193637389496070558121090459835622238689463584304445612048553013,4157626257875815268946206925755499830683999937850050329995839379705018580817187894,42269848960903835281478738002482231,42594367514562262008261894023058488,43243404621879115461828206064211001,42269611266746657269405941041075258,43487744333112172858460556668048443,43893095480028267547037878207059004,43893333193531506056603218662593597,19148456740462739700920832449975358,44867027501375695995801217406473279,25963197756440607443559670334100544,37159692081219635016118158491751489,28291976046103176733013186601495436774322358283862810084746120685584701328953798071362,28291976046103176733013186199760925709574789398372286999455470055033952883255589246019,24016036898755768802897241121264708,24016036840724377838219262232368197,29857420399139886651724736125899846,3644646609242095408873055228999,3169281252668908119266956416072,3169281252668872081673844429897,2852329912262680086762054227018,2852329916837526664636671988811,4437086614293784211702045217868,4437086614293820249297304687694,3723878398533908730527935632463,3723878398533872701730916668496,3723878398533908756916214699089,5070913132336882697309108835410,3723869935610413541557664486483,3763492480381300689683561190484,3723878398533908756920510714965,3644650234838872628229737813078,4417277155518394959670354580567,2674044787859293618926168249432,216680227991626147812073671582868935769,4753961791930654664802058638426,4753999269073784576075503768667,29856974740725743914825768683082844,3941850149484205751154734601309,3307908778618033211142551573598,2733473164185317259833700914272,4991683760158784831759117456481,4357848780225334956889704502370,3723878398533908756920509666403,3248480404358026903089242707044,3248480404358026903088705836133,2753243933792595895187973280870,3446574990340905884939637888103,41216362200272439403626001102967912,5031297842006212819711761978473,3446541139975180761164048897130,3882421773158038008253802222699,3882421773158038008253802288236,4991675297235325671585865274477,4991683760158820886948710454382,4991683760158820886944415487087,4991683760158820886948711502960,4575694797429831507103957062769,215350837716757361802056450171237143666,3684259481425906158219733636211,4753999269073820613670764811380,4753999269073820613670763238517,4575714142308998702819847902326,4753999269073820613668615754872,4120096588261364548656664417401,4892646137836059539611007259770,3882421773158037992859834127483,4734189810298395324043813131388,4833208089955706870690890388605,4437086614293820240499064181886,4437086614293820249295157204096,3169281252668908119269104424065,3644650234838908665829293298818,3644650234838908665829292250243,3307908780684086572791647114372,3248480404358026903089244673157,3248461060364195340917863093382,3248480403177309174984658392199,3248480404357900795702069695624,3644649025913053013600563106954,36348613611995264012428742509991051,196739374353883778023249103783383536780,196739374353883778023104979797872481421,36348613544294680262278551577203854,25962722369331634563314672255538320,29856964829951874714095794441852049,3307929330356966659838521578643,41216391921713714539212265485669524,40891843652658051479112226904380565,25962752096817538851015082238055575,244588337076039802588127547318951384216,29856964829951874786206165306414233,40891873363220765035519318435796122,16414829489969283978913743081716961672618579099,168823957093254055133703095283208956804547094123676,1436860731144710599403240515491430352811605123880457373,30506011848043777960030392737830046,4549711394572603867728902718383357571207632032,30506011848044368562144912617510050,26611551472501989533895802172478635,16414290452791072162805967550126167650863584437,244591987909753951450929009756027917601,35374939035030261663501614721930542,354244615838900883189965544579389297968,22971384602131743580026479511051044201768444304615582203561398179002324280,212690516020814649356533831414234649914,30506011845625926320801142173078844,196739374185475575647508677245140505918,36347989618887365047954577283880256,1481023850745019859579198114395175669470529,886073374391403111043590286459438851384822646024967491,47488005385650867809738783000436189590894863530493219662232857285398631754,36347989610424589072672802137445707,29856974740727514964384231824332110,59303795131343256102683243438141650581883735514267013359347858575783466327,265862395022569459364706811967606887770,1904775369673984742362500917250112147222221987839227823628785155479878626869089629,305740289611161948329642283204863235423,34887794776707811614198458733532515,29856974740725743986936147869996389,265863855375867962913309200399693518182,305740289611161949215212099532488086888,244591987919657472651178308204752180585,38944762012251852933385782236812650,163707363415856724000925370810305104239307542402413,212690516020836410021178806148493481330,212690516020761455292052988652118087027,353584951541336113086410922290035365237,1030865045818521045371898863416535836930297497051932287922330591946689456621986188615634490743,351586728002396426389944414199244494201,25962752094399687247816819930994042,3961659608259324773984574412155,36348613544293942338457013966607741,285799435537612702230394078295844394369,904041075565377960459003537419167261265533050274747778,25962752094399687139712835882325379,1341079759528382104999911124498852189135359725388961159,168163001309466411317407255848999982475,25962752021863695313050305719440780,38944762046106646003185838929745293,212686865177187307444816908431369082255,119642852593410636267825210153010730388,41216362206317068501699146976499093,2599417775696536220268377192238943586345498836151864235414,196739374185453814540087812542514369945,1393962079453521437660898362341714326984096,11106822023784523077279157907352514671982417315,41216391921715633288841700593538469,265862395022569459364706811967602955686,305742967057593103798700479629672977832,37159860451945310204367207345001898,11280538137644487117459915507465246349910508161107757503915,38944732330706457938591391767598508,372204042546194121397460360335843202478,32453905642403350847595833979311535,372203474559489802933572223882201470385,70352098632433478466190165050631809814386988602278945965589479317733748528396701203068266974553447274868574033334,34887794776707811614253416866616759,196739373710076376088194644050213836216,28291976050626305218845850485228678376224229684381168860747705218376013204262904698297,168163001309462782621342897714443851194,265862476172013705378482625205320029627,1481023850745019875295676635358312045745596,180786690887019922300633359198328100286,196739373710084838716505899046529111488,5031294214637899650934769096130,7405832655303098032860191661279645585153106096633852204485,2613538739664294927456111094016683511911878,40891873368057206490011954241607111,4575714142308980684023291909577,353595011675925481313622101479824365002,370279707892999674916651273936841438619423123298027935576464561636,5027103245459758475307497834092440613105664032414521628151,150206856494454568287738547363299902248009619633319716781353361133608629810676011515352575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 90188259978645909033104897300796478704134637483362401317898779135307073013146883852646503122648311606467265550414782474665552107044394590022120279821927091603694248705645330115651715927616714595696159959430342778379098184595909621737970613588816047472628999024239464713405364792978387962055914654624403051960851851485256411992002996305874876002983011802189133380365092393325891751540783562491182817114455353739281273674819811221236793454617726310028367827070463573735624223016604420768270259372975903262947097820573632412919622448366311134140721244394858353032735409275424886285879036243309167912292344857017996754541547210742609741346238368124787861269822768635546458164277124882387265717019757108686022875398089573438732453226957576026400170979675815363832188413282843450153564804333132113841021674429282820228674667719366596495024958512451330744879995779760764631749478355261408822875724127466507725971624624107640301790106117924294938558483683818124303110845226069031770239300694943590895327139021597341485016285637145864462975408305672124056812086291884162643636596938807125816378669931653494605807650231851526560983088618825936329017644530492669153270330202003848079180310750504119665886728125371975712046689926835264011762030206226121163159818349488043375573391689685604741095974065583861656003881604513646446571102279013103431987772065481248066599663886849779750285967197624219847379535641965825606536009144044392614956357542982980446788387162961836188448905481915377521901910866255047128164393512018669200475236544537168704460115321415936813949445581660661935248434956144025091248122434015801412566095124625296525989756985443434439928649416847493824736507684608143492672584646030527789484323249427108206298342533228489917244255019345273100785323753574726569736940127045740901159128716540381260049730238444824234841557182811894743497550352471533151859258598059148407617576887807850282129761379303521829728159009173040870786185564860132243314398989999043490835844181020052146506109361379844739702058403437464176446030810709142411733851862015115890441763344122935103677429335201210288412112489294954029359138078917999685519037058575646912550919240558805915906186434680385580559185425959395912715954715342982666873155627244753464528069945312510639664773356530153087917937937101772020580639879506330047531313157145348630025192876470498050281055179117640841681905310883445098190163709839509050109762015736082005772354439290796821251294156033271780387970217097380355369533987598987081658672647942576931465829096958192911498937409162022103978493282752726710047648502785243868165510423018272556465143094230067253413921178265592880445562864941936834907364452778115383074567025913794409695117266597961486583343862141502839340265016857514484376872540363972790940802049847919391782236646145391026132982566538441469392869853005787078433354163521467828982882275940275916058320241244341272987002024077646308830009999911847382676026290022411092230531008468140243199681315285184258101914327842103080156400903050748883754181711773264620649456232591432319819288978255106439750549341524430454988242863628342412348951246698588153747928176243734936149671782733510985599026396657017122472413652363130203402519979018851132559069693117053037548354359687885241699100599114429579700587660169093546154290294468768540986752608940470645338938708209111140498364160698401361462835621565563181899221018197375312080776343248123218891848871937842323039343748633971284345538565117415911771697410850862324728102649986077075977292233252487514705086009995774132260234490945996298053623962392395269061667104418821319023955797086288297929884267362546320936194974564002917879749781148634610684932547073904501242869675288208076554792368028839480837934864001946600591625167331966528089290227451866)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34887794776707664004217072038155797,265862395022569459364706778965074810482,305741587804222453913786439643521488514,341258444614200906683808091031364788934652587824748164,24016036887872780005138174390310534,196739374185455023465907422772567742089,1611692281590009251704896284016334478776081,285803329839493228493781202322612229933,196739374185465903798283954435140097839,5796994133755034577786113395244497461675590118990002115650786989184817,29856826164950110480508988338771839,73926408748996567049215931322793485511502222029133313504483212,3248617029061636549418909177754,27720446607416996460222294732930937834002744968355544811008814867384735682,36348613616830967308897256181635012,36348613616830967416983647238526918,27720446607416996460222294732618651162686760356224924429481707350964410311,27720446607416996460228282505272887014449809203964397732176235392049190856,212686865157389938222591544091252627401,8444846462806204992682389487827762080695579488857737348988269515488591388541792911660960303912949,30842655374427351834921709956795706937011899972966416067690327073269535362304357177343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 65775055310551347854546558614378506302287652915780919371224963830820993627142504493642068062161310136597219464831909793293253963837115881970094345752762253009340129370652896531947508330249247206131567907772620935099346456623781500829375171048447487228096105024885462317866748879256779245154319174623067682855780237039341746363926167666795827029914280096127811308724197703745022450008652249712899688567282407713428306557102693691049042342586232651304572004923158012073472898490264249075458386503251097191543690843802567804185210594551080207857869168941753747548652407177610965205562392344504275135684989044626853240969834861059243339316901175841705392726125885818511388354126660267841893940247138226864752279215317192552411749196075567831120019172439253463629642241911919252049814042243783072991487494165932708011451520794014680484064755126410162997545260865192265749527342663435312803189020947128430126970429110066159688590663808469250497116345670670637486348160715775458042309252640232485386867116484843825083504287250232296892213139094776588440889054092534305155798141072896159066273940460760979810329623829741583651074549756058767400460702171387500091069586132071953373556451365867615778770025298362851331413171452471442191924773418043782591115483580858420009193430940376927982752289220468048617852618425977280664924426434895207089701979336820798344040195539021710852201395049634662187801381698632156120311782226035392240155474098247580942296455508617543640445174335034840897123902382433560166726882699545056649567865843096887337288662267048935180441271967394934682470303118538954420216114207573536142724663210071802103190197616114063924982582573498397632910625717458878920064602125387177125051114759539759042931884809056103608970304704295594415205078755486649825366315923672818304154816938694125193597971639035352318018045544468733233841488974687284321601474841077201877446897359453176126691927130995314085490445648422547414147415759730276550217961860134932447850288431020593627009218400901640419773259654298544343606609669635100280356107121422119775194064197940835545634163353996317928967557536683983564342427571246300977560458196360664147152134780303980512555138844701144661955285595380547661811912039980358494313124562642472612607126645873740617825241506546187645342443426974337193379199787798986367380526031007772184556360180366931770882003704252077285265823124209004362558722801906068206357247633822497292653604972269174376233571336728163263769697776001759437616534877918299460992886304724247288195484445586587559867661856974046729104279503842823980925024241456240727454244960166092126736839459850068676041273591569928578437929491694580900584630374140854036738755928352511175530030140410228974922897067324259113632424825948307299298078606900785994853515847732312604887112413319758108142677637093419376684973379701432404960015795527395359919925370408)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36348613544294680244259755021211743,2901980534962489597410538748409165874567265,41216391921713714629284258033080418,41216391921714895220887385137387620,886073374391403111043590286479992213703827217709570152,24016036850396079687169859078363243,24016036964042337764536706541033581,37321971167507623768638601145194606,24016036887874255834744861137049711,36348613611995263976402144514283633,3248480403915305045320213469299,40891873363216485354801648857946228,14274088619341189057533560571699034524809992313,40891873363220765053538114991790203,904041075565377960459003537419167113547460873401145469,341258444614200919313745958197302217302307576102361215,227085898607960035605355827213438851593714609343964262104981415971482830477440,904041075565377960459003646365151356846409320913737857,13070008007877329390585916222886971994437736606207309879427,38944762012252443247225932884711556,1101591521132577405905987367026640840396003506485926021,8377990931120703362704729185733984299777485499220587159049396748322460159214385353669217715787911,1611692281590009235987237189431478521698441,397739251164516792961964172,19148842992262549350840910433327245,446096283949101959950211216,4446986516095056019600655915155,26611551472501694385977413647636629,8438462950027488275032746026440855,13630809339457348391521168549583002,11683460271360928952060639893887133,196739374185475574466917056527728810143,225988638144532623706312393794830080161,9024219817992745001124991616551930683035602480209349613730,4009548080377846337406193896422682869652011822721985072416371801951643262367602851,19148843016445345784024781799430310,86177519783,43243127347496064133614159702169768,58420802997591841818116535014847968852836264531219058215616376540489685165,354245183993966258135752028319805184175,26449272401930184010181749831211184,289791500574969112473386972039515609267,446104400660633770826766516,29856974740725743914823576639248566,180791640716103037802978328794078910648,249905249059174629048298761330619095226,337644682622696886934710375181049501883,25962128096455789640779783964760253,285803329829580036330057194135986018495,36348583901434321181318742463748292,7405832655303098032862185503273322958962461807224272722117,25962752096817538851017280993007815,29856964834787577434037588602558664,3644650234838908665820970752202,29856964829951874155576872342689996,40891873363221060201438898713958605,9345965986122333513530893806475782862960816317025321125031315505405124918644625742204982633011410,196739374185451395950524763940745124051,26611551471292030570492455897831637,3169205089899388377286107470039,31804799165710647363615147497199833,29856945013238510993142506262534362,30506011845625926320801133582129374,29856974738307892383735677410908384,25962752021863695313034909334673633,354244615769565360657607717522465986787,9345965986122333513530893806475782862960816317025686500440648231134675839852804848988693635111140,1041742300027648121659454734575142978405582151581571303,3723877189608053087101741963497,196739780467530425495439910442933426411,1860287681396408611679074936532491072612598241458801113404085676028121235905943788,9345965986122333513530893806475782862960816317025686500440654212660656865928865912255573622102253,29856974738307892383735682780535023,3723869935610413561348873787633,29856964829951874786206165037914355,76562153358314156142845082062649613213376614550430612683993626820048533551019487715251459683365525749,305742967166545125882749791263095396599,244591987919657472651088141645614848248,25962752021862366931282223063636218,212690516020836410021160769758677702907,196739374353872896067342901056752883966,27098388727737259745465289083918592,30506011848043777401511467148941570,3644650234838872628229469378820,29856974723800044570455812294875397,1611692281590009245660119557938603012364551,196739373878445893723133114597585918216,25962752089563983933305310782462217,244591987919674398055338741975812839692,25963197680277837977869680838187278,186104251956814728986137381747525163279,305741506674584039602324779197553580305,9345965986122333513530893806475782862960816317025686500440640920056091331428881600022022061136146,3453610357190329191041648706025503626657078783980992065363216559344293830926309651,29856974740725743986867969826724116,350936555684355638941192705867319154966,24989711416483701102559725712349464,25962742176372263093350481607530777,3169280052597579692217973643548,29856974740725743986942745207380253,36348613611995264102518327780743454,196739374185455022285189681470086093088,41216391921714895004714603023604001,354245183993957794326849152608494524707,180789044280397931634582743388680100133,24502874167286566609022247913330983,25962742176372263093370273354127656,212690516010915964745421141548668557610,180786690887050145888953636101090941231,37321971167507476194809173950994737,3723877190198438993646545803570,212690516010925636152086164764332398899,389033224948692338042875822829891221762124099735742262739540416978741856049464,25962742176372263003291684005386554,244588337076025294150126596262206150971,30505942510100884899502292956059965,353583896776796470836774495817057769791,212690515951494842859830994535776786752,289791500574969112473224703885473126722,9345965986122333513530893806475782862960816317025321125031315506216460927752282067863332028782917,227315350279731086245170045999448267079,354245183993957793293813470082250152265,359053624936848659371366732,455767690506018993347860816,2703702151933648721566110947665,196739374185455022285189657278682405202,5810281573614225443815280243717719681389806037559324091871317038766422,25962752021862366931282220647487832,29856964820279139865504664390113625,196739374185451395507730837582561974618,139265745671426259182853904462989909394991641000279640767166734637380084378338727487969635,1611692281590009244450013146703256426387890,24016036887872484803189796556544448,9024255702242446163540500379549015975399661365344082729409,125838018466265713425347088939090687961636887259875948860228561944576035404223944763480514,30506011840789485334709255087102403,29857420400348812579478538015906244,30506011848043777960030392468412869,22068687851210498055109441380162012,30506001937269170889537466087021021,5431631919824800649061546066987599101437709872285877836582871081298166803204383076728606430633184986128292319,30506011840789485172573072236780000,30506011848043778122126993704917475,663041005837988360481145760130322155937220442188847969326571179383869473008021324375595736556510715681256,24016036908427175359814274518653417,196739374185475575499934724654927223275,23853846944154740722340333189536237,15239476714045536927210243884720481479831889102446487050149369171211253087939497925102,36348613544294975410161736666749424,26286993318060046896767398479763953,981873342138933371907235151074264588857644951395211762,1611692281590177674412758276099764379720180,2901971892952276043554826052449351789287925,30506011848043778176238367545793014,40891873363218994328232227413596663,196739374353869270913323647443304454650,187011507822445215039170607611665507913507558052005000469240245332084631072258105257597439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 153506209990544421344526639987226615176468654931748141941884506726537793312959822271322748629759543092083369180349308172697794067534747364990927293498230466327487550646543662693203030201097853472129500318526452925643930305506702490727910137310915382586752431516773524900262397508711172653806868100524897972999518833868012124638631526698885144445532085557807733874350623664071214670879615131826465831988366483458357308077095691082349510840599651567972260023064228519223148476289948896809871492718549362846638066233054125067498996929580214499894356740919540173741676583707862872631994658535770683567906984229881704880666890370038925382958464880012796633864296417033304061281371293761285355304880263212631125704583701162799889288232365875013726599421521122218810686949369791482231856577307109558270251518067545510838523523047354235379010721440672777085476997953194139359866063174994286469089559998127879126786945388200517701976135994000866335813490727381632587289138168730439706278361969133015367404362141648657719915434267395258753482063195272928421577120503344872313159211842101683216888850323720368239910359853865528822623536670630328913688579023950232479399405460089163191091913995036584168074710710989047127277588189580273446042686213825457779039061360573152148735301383923702358529899748992676203414483576791022280090982928797926541010349121315457215692754311443761023900381597633375792726895549104610312824173713712462647236971745715336101887286629934820758978982105941673813293757044691564071203649729127439932111990872986448322569333312495388280017786467213380037639545488871216203359837399137449221236305095485933630597294935047360593448258036452047336437600999381037785612099467406941779069544855575102293089342416104158137055578949229638599991343691390072258725815223367285627081281719013060786231287841077209316134205669881497551768386458987220340799381675170508637140649343196122870539395643448388538514795093722701262683231533297398834031000965202031649071964261490836506715405184042591316933430024816871090681465774902597512479926388033365248326163855533816260477331443146395698826417937294377883022271234004711021947846754390384015489889829729742740040827352117068143578941164112783812788540707782088579304427927489209453391409640158420038617194100504155645899341139199997533086025490000633927592234635794429504316080866395668999440389038121068465324882458316644771829148618532084927281523564474973344059013875020104980808363749012954026310468200358391466675290844048272404039731990337261874856847436786241695524614162503525436395109318087599269828108873531143049196377467367016248627735972548868957309521163617938642705638562542051792461104975533069852438917038377811850472831218121356835857734820842643760631432565971167147763714853917386182747683578039053037544423496073425213570397117075507434698817650192475867436101917600993273348841380560659166451473154086558130976317178773954764538047437131938587541829459971425233881088947951165526777712432781393480149222696644319517582013648294545014025856192333948813191203431750999512017332394266740371617620122172157979497060988269625115683762839297250056188781703103909976222447108639231944857548599734900483944839953217895936240621823816672256448558262718470056825784958718437096907010357995634944365176630816160103278907930278642916097710339655048111709580078056287620002685276820365964398240779365794849703013167817435139388043869612013407996375189490170959093276808944131244224745995720197048)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30506011840789780482614431218178581,957917871879315610108922875606253559101967573994183191,29856974723800044570442618959862296,212690516020814649356425727430185982489,1611688953327415915705866931619878406756890,119857585710319015125355296985217002404918193134109,3644646608061341673967591004702,116933333969643018812124374462030559290551485864481,196739374274607259804365754329939352098,7847263206435353608721935949293178377477980829217779358245,196739374353835420990374437826412976679,30830530399281401352353118770600489,34888101777375073651259213396515370,29856964820279139541230102888585771,265862475835275876673440246468148992557,26611551471292030678585444024490542,29856905399157844589160423312857647,196739374185475576975728293747220060721,3169280052597579674625787075127,212690516010915964745421159140854602319,134471353617613855778234573203020751582615065336402,354244615838900884223001227105633671763,47489407342369670171249490091539455781509289518477279167197578408676039252,153394308017087187361526537239344236325605729213034485080803397813941111407996560174795900255673522777,4753995645838190659735691205215,16415090826825700055800632573953440793757129379,2003795266946496588838275863450103894022825,9345965986122333513530893806475782862960816317024590374212656036364548988872242379414222024055468,227085899025847439080325294625533219134540954686155537366104884468104864832179,25962762000337853134059480454011572,212690516010925636151978054180261370550,30506011848043777960030401059363511,36030374943968871271809744056847204213695104270603646835502978120159044032772206970072048766538423595596052915656452309359288,3248491284690277327364642052794,38944762046103104066176495039060668,10128663332046335552761480602193564267753428424977302939311004388264484589119905325893577301849140721878342338,2941499083746621057438617541319,29856974723800339772459163562973896,81210061148478056482136649295274558614750492309722503527527133877914856716292533436501760346282891987,197410885599160213933145639611781651160,18423931273075751146755429730939428112694267558600999779446881280997390161134720802515543584447195,13247339630629871858390351589822726927346473698,30506011848043777960023795399170787,2249035438235572562716359690352559682000761148824898907254839490769407468079687450477308517198,343611197768401637097183593223635966799,6969593825451598071273005129728970432821091013605510627438522326424402,13247584645232411431826389220323778929438595931,2814859607507362968965365026380577339710300,275037781990555668421778173882629548780007635898434087921197533897944541864536747914304358,33573607081460369248310921294433628531739871973078822535680982283360074437258158316392,81210161386983174622628539009424129681281474082320011986563379426969549302196936166432598373655747484,305741587804222453913786512211288923037,44645758369276766093686305725952300767159811351516951072361334151005689990600477547768928249234172395226642095088,877082856487359434441598769776759595466680840110828247134230453241,5084395547928645378598826184150132751235709130799515854814110790504128214284435283444434294960677226256880352171002207231]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4584873494265979560594837994732615389401654237902792873932580457399678450874585025006318421864321171568913835603995847138576028255725067063854436889381340573399885246609724617766523135006810610468130203619711565670277808383655188088250625421675379505268122194548399867321428301728212282761117561819691226668695113124489043340845912113242829764169262702027991943581181460318903469800965555439911407679720859681798509012978549368726709325684083268907011429448686014792350677687685218654105743710886870571069313982092625109910079737353919138352379523385481019539218003435571856376292747509003149359587920486873021206696576754361102389098877607266829676022422590483671818354224192373398233535547765269164080500333402415822158409595081960371307183742581474116537610667818477974495547374668682316893450369542481543928933516605212270598163563324168818992097234102050650677475139726993598845274308847187188904624875998950584400213632350333380937716323699645960921234555661102620390309154766211871743415317893321425484208498888196965947110648608224346830487058236764789534860144505291470582690432059235179181292007455127450668588880928402608096993344265217010059664630229162374515066144312800403500691374536335192483213930744734671405882018070292432173516080746278112298640839604397088527775975277436389301239226847387027715183322218552466656253988963694512470756091300618772684847347270925248051379061438881838437183693401946298565047716193853783738606075299399623750331454028523568434415061316268674997122298236526222658433535833071555958173272731847747337193914898446419399884754860458464708430058261144748906265537682168044855926321369246252023504850644282253203514255693225126618187116482819816105216752345982097923778014222368632367326428699750795369619957641876867910461648326965144369981965384013454671495023872890029935681229879805149519941841545128547577007449283072752744132689019085094418729517620050606830946526185262607096546068128861997533011559594907815375976423423780686229250166792470444210537462232601875040566973113441982787267834172542241762113463380510784221564215725407472356699951058909254406317781418749357012751936212349423592443352654327237873670443617499732260091078900171000076741837152614119220751725308942825104959281179459968866918422432441056089895743493749563035459695280217389029506718435386220365817725352482863504827696778778997123726008595017900055482541475289105217360192750257127473368220287721640416438277933046023035297195911328947788338371986871770509430082129598928953488934978869855095924678624082186232936429110170835975655803697442012547914516039574933034813928029911692234065567987166344607347186879118300715195323610000628125000822463353552619306868428162814490238729338370091187751817557983220637801555581396718851216153822335733642959090030908006925705693694239892094441968048078488031887838554303346082679131240288746896110467166397061097872952916986798974940608140916608875003903595760440486225514356)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [265862476172014912385840856168432933928,36348613616830967290882857672154285,359057019408000589192338672,1210125705405819039706625065897425634361799725628806092932608101028142350432817128919835712758,199140794345482287699605245233434311203093951683835,4753995645838190642141626113276,4536115777825355249546074103042,54455112777958980427011,37159692092101738334143883918810372,1426203646406363384273394834694,21905774902143333542426947486850311,32291636424574613711620169785253128,23853123972658047252902510973787401,36672854840491326993900825301064971,24016036908433078317917861574876429,3169277632975053047279622987022,3644649027684030461684249828623,4437086614293694133112160034065,3644649027684030448490648083730,196739780467530425347865957849767320851,3169281252668745956693143198996,3644646608061449813135206030613,23853846944154740722340325673245974,3169280050826692261144004304151,25963197755239945819309065552829720,5159836853209985630387390553369,9345965986122333513530893806475782862960816317025686500440648231134675839852804812959896616148250,9345965986122333513530893806475782862960816317025686500440648231134675833807437845123802360552731,9345965986122333513530893806475782862960816317025686500440646237292682162478995493278103214595357,41216362206318249093302270859582750,25962752096817538851015081432751391,5308427139790646515001352920352,5199430377267353556949168987425,32453905642403350847595833983245602,5358043881839388128300522249507,5159816296010221388152397012261,5278658539781617894542712937766,22068687852418981315028874801880359,4991680133381109799695511461160,32453905642403350847562831451168041,25962752021863695313028312264908074,29856974740725743968868964479966507,29856974740725743986867969558224172,3723877189607998975727633210669,196739374353835420990320394630884531502,29856905399157844589160423312760111,196739374185475576975674250551691615536,33573947996894002452443050463462040413056073420879953865159803164062168165755304549681,30506011848043777959997407119580466,180786690887050145741343654714395565363,14274088619341188819839401179447089757147405620,41657524977319446616675792362226858838780171885877,1022703971084070234705167136930418005343931335354075580934659298847594481741889965088306404662,80937622782957563535296113297158466300930229759380855630684958420882504029299478073192823539005234487,116933333969643018812124374463653944861820362956088,1101589333251067505020140578154893813589636011853913401,41657524977319448158416254658033963592196535983418,134471621232004077869383223513994243210203210652987,18724284065714704330843539200620859753020300212016431070632065987835110637990482630690230931823933,48552154674371923909953,43829788191502278696258,55635704398676391730499,330041766593454182076882244,26773830569670458128924066040618309,41945072953197184699051416328707398,116933333969643020678660668436719691599945826311495,110355506171332270396682402819027104447519955098952,883690587417443010141411715751191153053456997543196120488156962121,7131392996558560568125431551470896172697574337916505007342235691359562,5797046794722860128326353770934429125824163870228904842043767285882187,81210161386983174744282483353235116563509507457333132044179478970200901233688260661969938824099372373,81210161386983174744282489686167311681573646876032697628120116869463047672660041810730266988386557279,1075158686473482599114723533729043408171690821616227046804158057534228684725846640469055035424266923384186,2996128589356387028315911108959321609940047043226382669712853949978089030880325322832335947534849610396800504792518598058,15353429530123605943128432691750799262231414113933618679992753166592612277841116898185100570762667,76562153358314156142845082062649613213375007269071433944769117650116414110441302595554225346788302274,905533234124727759967189403449856474034488357410863417122580914536538647956031471970228139295380958260679063721456945027663326476641612316384767]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 791691128057871675787817661882720200698757802770994049173822943507076355202835418254809555809976740930499052435471471684279145338590943577611711044221603432871267883237554012965410401640220013338333810364850333256838102375734242556656246117911959510629088198714616682811969683041599549311172520847693026356589813120315321910003641291478680236044742240302684234068716031576071320117588762171556931932213424980944249763854572196260279820777075500050428999898629869608252473808896983533476921920294091244940978985872842321370292852078678534213526881546641744754697555980419105182936325788887040431451120607415330354911913454239108659347020814815503145550951687729783378893863647937623626517693660688338473830255660537038093127655761520133027506016528927131712432408287854623539304471738920114637699698911886398153275154119808689721426485094735555706434748224633609063427540627098200087915574895745287044904535898326955155805612980401867067502048706889153405514602282121362208291760648309584393251850755927480016386110782220217967187601065435345403750824300119077902792477354260956125153543039860021301263439128151519406360382783518527666493450588712836252847390467939566106602846013117709347978479453304882359984529822425480315541892582566960622616161224454323471241582664134586698626675786272629422291292455810146331816332630275429191574481397919997078230781299901730530964091195696217665669875635350967661958625624892605615110516776448583766670862349360187293158427790423853602348629112289302410504366658816733943244646941671623516429152365429009220688047256433320212032636643064637314967234992114443911627930568677061570781566751947221437167800797674122925232545236127838647791744210435268795767719119834435200910242163943819957259855297119356401373202395894933669854576131217450981842174610811997030693904144964140148660199039745615127029705916598414878369561400155701909665556742551337068061280995795908536059132220226290503687563327906195977431812862356838803984362891187492171544229572740004222456247661807719396144015240753473038785927611609405645922364267954321718305067921194767445469893812414571938100512382992811947603535229510605695624321759223020280721432369711938225252880428653291134347872300083058698719147082993678384933942180997124435782867274479173310885090963592234637924428416986366056449583361115098828912757478061102804975569365124779297815158695920486229245380722635353893741976858832093352265966611133363870686552781523838058465208832928931886098526892904091299085162234383876342150599043563444477101967139262717033754196982018886022420949737530474086885094504926526024137390581724781081337647368836501060800163171107304835675008819181479676057782436109133724124624709660993348966803102013547784761587073357295300255673063448579425498303129642752401201213750737618596263278490344120135439870824278034202702578042882946245894463093012582892237055684262964542809336795238550990003773186414130217185867961255676782768545835667686945948737278599783807096989751892859186546397276971209418698197729918037660603257170851185674350940458089511595700077895410001934999714814380364439414331886378629136802669250)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37159692092102476203906832300875460,9913349778684469736313746971223144485539001097182273729319442825265289090599937001154842762256076,1393964742453347254779016643891742931066605,1860287681396408611679074936532491072255710079745755433253759515050476581947547374,21905774932368840270103697900543727,3169280043742926342063968493304,9913349778684469736313746971061376575401962707819516005105302971322650687352949061307294642446135,337644439194136124029776036975147917150,5449921675937105333832868715287795107145532604296750031553624672052349099941736870228441662301090298204364746,81210161386983176079882215191352453796194478835634958445282697892878034515291123294786754788020297702,2373971973440353332822661843203198518173672,853147075519161164834941940923395498718146150201280026866696436829537021372759524834383952213016921954354297309156867234635818195573564991107046154648526847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 37493615790945051946887294587385590085123911631586424473978418264626603030896750454477664100069304745412181839661898409379989634613598233813991835058008284605415990766201826170968788449140956850194394510599809033552164251087524654067065516877540789490219805708451828974925100082384045990227388287993998042165117256160496691652569238316476337178617237141561907405051178248443988516656384356302719724052271252714936800197214265104514390820393152381246847824439589121541620990760801142979350416461596041631453805502922932727860246472798150192462955328419116217316502314760348394431208477630076993272214722912017183554665886369115267433075432353937384571629051126618966052337719052476641844205485954032979805291806907304278176670300765399700324196808931399741631128158613599467608607942348181274029164182619007749457271538034737770411658133310668087925615039217414444310764324518564100025681739911035003485154876146640735739531780687214205798227498966113893929567168163614845137133912399770184842596063328886912546991243985070491749432523533868479541618881211627734141528525197637952272779829606971889795879383160303271581948488252171387229022363249006122120036701584188570219728035593467070865366142780923404778149885642607610366618765400131275758724395709857972021139216328411975083544467944419939043166792143946709857255629365430269487989896637607259773867756257934668338019409330753248016988552213003156619758224827602360285615165526921659185189143428286885975945028485674178509663539948229055492499923398447676630362123195806852779839858165322676011264191046917679201433522922739379187019488625757959742347904367476208491440635832918461862166939575037233491899152558477841699754197755617574404920746925641880038995507375556508547591973777054363204299078667385081881988492429666967247004344565006836712524606771728952351713784647732710573920713895163343997822483714767170728608938596567007723839655011404590884052226326382703246321852770474314230755614683812641298422754300522499120127043798024777277039220145837150766388210935259344460752883641433047600897292792088333077479146686740119691174552181753508141476675412399200953381224067500156509123237194832227152924147419439595224163835836438281816258413197536840115482902245384094758328726580980197410324369304533348934453412754523983059510032233598232269028791963640240386036733326014927083276954271457207575581397686108920871075864968682072486682440703820624854332068043238007506379330431223031198344785188236276772300273082698527132645169945627276239953701391074327039862499837063830680257312911267543874253074732219540471786548659547718905953807213489296239416855398462614499399279579965777864880753632472887382616251123595496128961569759318509105253993076877812804548866055923448529673230549929339869133409514432)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29856964820279139541230102888488978,1210125705405819059608611690803390695239497400856874512341955929116534507733514278712830435395,244588337076039802588686061849445572676,388070205934956382462779463,26611551472500956498200064340238408,101212266569,30506011840789337598651277476896843,244588255886965757657746647278043045964,5279133646005376947520297607379,76562153358314156142845082062649613213376614550430613049369036150779609772254213690608931131527110871,63583038065827956744964787890786264568128191340769,101209907427,2901971893439123215611988925883110001844452,244591987919674398055284646012853330149,244591987919674398055284643804702351590,25962752021863399894898354881601771,196739374353835422318485967937972248812,180786691213895330479694563797010489605,1878273505521935811774504682764513758852145991827933106380570272100816405257289451354043031828,99063210261,1595404420911676969007388216165292910117578776242135318,23059569502703561583224357057891538744301953305,16955440185880125502152368656044448521541422250778552210865033402503099592664661110625501429473562,25962682755250377395092883033858331,15239476718570211377256412053456959983260887427019941368680456008695246825902275928348,48554226356589330276637,7761601342344370996689286117579361751046267173,1860287681396408611679075279853399324788192220872644463727083085108881469210730796,109370914230076741807507588022336970515765768417043935290787820892138058443780110266662839128363737389,168445557449740680845320418936699589490347192983859,212690516020814649356227553649929003318,15239476722187609886507056670237527785980181179092118438287727537707979258075577164088,16020945856669959273611704137991982372435470675396075572304567692758878230086645141499929897836857,1860287685372340256012745611994252695022492892776427526868657072302948466169061690,1860287686697637314276536763020493822670203897431082272391906534329039738800021819,1860287686697017227273459971888330158919486335261866994578040743877623698872705340,1875132594829878843284212494993554806807521799521464084191854900006686880681795901,1860287686697556434436535311101109821624942838539061360958638912611596427969274174,1860287686697502514543201009821520487594768799277714086669793831466634220748775743,1860287685371881928689269916609054236757970932432143452294034527468708035945406784,1875132596155068061761335043460617266394884725653424281137414199742853738871759169,1874197940021087245077224073406067256163087455090255409969819507699286539260534694898185642306,15353429530123605943128435231660876139988979251568008189685108014123849485136501855580317800309059,15239550839981334818693437708227844278732136349389958398646797543944899169517389848900,15353429530123605943128435894228525431883102845304570968279551449430310813493611151182643285041477,2069754389974304146552373332049645022058550203381149791567889162433805394733042848981871337798,8477801235913641750300172318793216131914649001186942618487382357653454397741461587341377653746620706339266887,1874198936246015593051806317778253191323604517650799201548517463360534864500168510460561301833,2069754389974304129363160017986805143501644129696018998260331884797988512258897720915322315082,13350941678476104055610690350718823426281719594175438569415242768832321088121020429281721701212491,38676475242402318708199296077991143333130745130843240476757896689363307575075580274542730899679978529792253466315552335176012,13350941678476104055610690350786228230869682236982086382987055410798032789066551149577744874053965,1022709442186179773449272147393769544911570885268272732175070408960382263998583739917029974350,74374902633531144218472579836636325189985689590602436878123251211646762396640563595813612018584363343,1829384144766834771181274598315828734444643195941725310322106968782947786348652052343307739472,15353429530123605943127530605963709607212232603247627815405004342368649168229943593205255978983761,15420179125990780870843335961824628718602336084782736020651295696093793869755743371142895746785618,16020945857664727163239751542415811699004062779491588536907000249777772631270676272933217025237331,149014833661593076532669739891298415473195121781813131628073959654860951936314810369874331264031498580,252655565182405648912645904341503883634462119905248137390390367158132376096684975245599061,15386816557235698170074835427465179702754052224330963299768057364272720602135048612891095426244964,126048867998703863675027844119177822011562055695002595305076840900354206317502084572206219666007368063,1878273505521935811776713309016745569183826305271601173553329915040763072888930476275030663554,229281251639501332453554333237896307978000183523216695857205770751240582707564618237190609,42594327971820173748910929312260599,126048801236874839409104833423559078029764743785781899973492392606603655026209497715837887369923633657,50910691900247436314620851348442671187338032126168618453841937664472031743]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 390636552640912014435102437347044351884648621088614333187291564514108883195213870598878202644274259612490568844288038552144445024102743688625349854159339278318608249782701791721180379038115001152121061966916815207962807784226488968890514538820686481164468078421670197041037531669684961103398980113622195280401718883564820900440376159943224409461474972328563839647962150277774325142119897835594700561127938112850076364947906581866432292619521287852894244235330036268678608816262115121025082961390119387285149168222701620924327232452756896534569351645415561316465484042514305042348360306991339043277389636626814293715899056877162682776667050385050446369882529852175236976811417343500112494949983243041089624211571977259245202448379942483974068200821467924182576043992465886918394670163959929509602323926505395460545336529190122233794771008390181495338946148054243748180511563250689597711454452793083063507945867807378493378610267180080153022340789388406235507138752752173486154218750644474006693747831737114797003387012066634371759634964280211094653798100579510317802075431304223400736221433866656273690618330678264488780152402999192524277298540639865195577599715220535417028403384349178228108081131969798600708695786720912208406081937073964056874328854051014392976942329083306924297669222695613314256808333981304122275123112977096692203994804374046245410530366510491511378880836045099795570507331454968409840411322287896969153967606186136003709991572054704800687728310119507555049601351534685568857421266943548075361570358914659323006474342698386260527790684546882361453061574631238515273831955344317306796570822008093290832479534016822002550040915143790480891596814147191819272894878582195514185293620036977916912319439673295600561278359223534984461743362220983174967503093521181007275718433458452678858295128772049597565400671319442239402425106717920782547872529753294984104450686876303904868775774321022578231742314459311320523950808407027369904522071302343207941669836629726979791526908413828665021382321360445823901996562643397638775690032796388196780812910866895537628214761411066163804788273570841785887704472222315806414764619462674308638859371788731431985154854299988474139251335963711724213433066836118513723006350541094552666136536253923612787484161835960844179492959731242266440713661784668195004922357856168416629150658084280540367288827330940961953822936237945424026081107190280647432464054306840312782423388844857336776108343340106070975796086309488976314951698045065189525207457709782987641949588280551892406482330164708699396370586552561530921582467917726647135851647841408238914240034914123408624105880331468523255052641602897087815540858252145517860189341223084121242378027322058427129864262291469309535613930960802147424953682113287768875569684799143392038576751115543375521264950453218060118454143243024344016274065390843173087143702390743675808741583941495436686156439161242182393078860203013978492157287036338525395300350486857050328297424563633786477608882206640800292742823969292560810087837946837535793760036874831613224606990096021)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4157626257875815268946206925764478931234509089837485334729717835915107189302534676,229281433779533180148254966157777558414718621245662540901578997347469817842021414016754199,61388778417533842626835261334284945207377304756766,30506001937268728167679700815880735,180786691213895330036846605238414877217,74124259742005761284287242812440177020685342782449750921814568,108158838135073633576611406277905128521599536964138,4437010450491282843585693622828,21905774922697433659117078279463491,168454522594340379466781588658668442859701811651148,1595471651057511637145781069908116348316134054427730518,196739374185455022727983607828269146722,22392938997731771167368489814074047,957917871879315626062822910633974637382914666137920230,194387434737612861030036070161658319362414793204456,7258716076169727321545649778172901950622073161659141169912,883743013771136959699151272264453783483364284415868284104408670969,7871783135089207699740047655433101289544234066405268497149,665272820928332238701663431026889184172049199850116615214264899118843695697721304628919752723829100749566,99389828180382568542418608468330082004716763587328,343610791872621556206735088097146544910,5120677323338031513768032314129,29856974723800044570458016686973714,1481023845552534834158399017957915971822355,30506011848043777960028193713595156,29856964829951874786137994779206423,517877264891338430473957727330595682987367134985986841,160784627706615053042306989768226414787526609478427,229281433779533180148254966157777558414718621245706099703000869040624875599386800908510009,32454083870705731396463146419364667,1032591779732478684439386795401272507342335684593727726931074954444945357089993350723341816759341279191888,25962722369331634455210688206873431,1379961911073319128723727222572339666587201720534803288,120216226643053584680230853848656364295513320825699,99063472996,168445557449746662371301451058127656622118454535013,1379979449092967072970291449222369611018745519815107431,487104103122063155363568342797475478976062444552686967095520502647,960866084763298995719095220484887620528316991672525691,15386816557235698170074835427465179702754248383760194133541920584686205489183777267107736051622787,25962742190879372856670636689335174,212690516010915964745403122748622676871,265863855375867962913309200400767263636,1878273505521935811774504682764513758876665920481787328107656143093166895303718022016481207239,25962742118342052648240021454496743,126048801236877823470325466646697364370275018283312511550218877249410803956724380192001899082796868591,1032591779732503129868906304287375632072779308704303881608548363114832521623325445263465622129617242530800,1032591779732478684440601074635604285446989393546900339422675442096445969473948031507402113101506241733631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 134907766622284903105998040349641768104581680813646035671147429797312440664492111639362333351271111663864141569666972182052422107490948854620752606772046380401150539153230200182537611120400254007749703478888000022390840551685039088877076386925809823594587659941316321599726734580948226210547152286854768131013839436682898689768574365681107709050107062057211389141257552831603884796282350476334990904790138648344205680005734590518397549548159815200490137918178521313838082939223461308857046174565864634314470147403893814656571570774697261709016450342118787435502727433849846367117866583800988365927162193753294799653268761345548909882157866770057971337787354388807841513244883801516599098318019773183151368181377623025568341155276492584646277383959271008077066599196440833121627489289802815052142805635596549173737934049555546797161559101491170087088136584521953749673619531036952260703383070021423970916253287844269140566304464621307738172749997739454714290147910042800883155923226742653255603570514648974394460923672868999598139720444979749140646213711518368111966862512799122905750584065922282366740196085138945554483959162200505687675308509203256502662386276955501327965782804665383210401849629740915246314148872188134483873908986973759462830712489075644868548409282284941994603161442086979098951952960729802974158127434541584452313005462146810973137615683712894706195597851549616158783369848492604956284151657432091927212463540773822652887858428576112250767100837400747757731327684577812631024614267462758948411741806700633490318652969144166914115185336061315773907018986273540860875908406527707461227838459260489980552133128099202873854534154031241348594779974777538099510966371911347839270071655582047096520769551956333514660474415920221168911630932485427440095775549518056695087920889093814802074494887017829502526952474016776256240200132336604422273019788618935419943662026332198205877018878164004593309070874071075559706696960704986169853178897672507903537141170218831530034446985973019618770964739122151354533887566688667183539763401517197480904476551809717873251805399984519965954498020536924109918245864653211885801223643148784044277310588107494581074107955527006312913257775942485296102644316555337689080995567582244588064026063036169929263779054109863223655355775734052688963521714405079454647288463072659798741987017889306633555859660756066807839036318516468532703114893893977946039312119699783089236041739315708481166486673526905620412737804217278170998262272050412968549781516661291078807516073087734922842944539272968011927486520623964818550281433560713429052820914624266473200007553814038907709751710718737617069296240812992656244183702888963676847471890940495502905629824390353259253034417249601351780357617478161598235448215700616013926228301418339409958872687929079855864035594264050314810144480531175483216874101239657475358451214739345298811554197649318794935448486207717935433480226627473934759552346446571036597464825524847156512210665484179248677969)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [957917871879315626729303276458142297520619491906823210,252655565182410172040969977325384713037296019686126537965124545876129923973673662690731070,99755203720420942364847687394837394323079843390538,284706037646750979804315091411946665553356689416163523608497464446,9345965986122333513536321892225692728395383269808650703985784783927945622923227843872717889709198,42269215117469833962630544577701007,156867321842132405853503949265734345898,8478221253777267487731379998406886946490626984358555955648180075273168246412048714554543295276203,69453588547611017783619982235624160189964202734050286005170779905238409481349842231532740966835397804,69453588547611017783619982236286727839256096857644022567949374348673715942678199340828343292320130221,69453588547611017783619982233084250113086445168912651615661087550390878244142546846575345749605852334,69446368038885401580616028131231124989585430168647932649301370461754970177296254656391282986502820831204749714607,8478229413857051953369836485049232632738372550324744675597121996839895544604692157778760759878832,69453588547611017783619981330998463023431425987401965624796499801566654281032935673270365905014072498,81210061148478056482136649295274558614750492309713520772954791787193435750376608303779734835964257459,1611692281590009244450013146703256426685620,1829383148541491384552463633422662032880402509392428513969868807495996810101746970107633050812,8377990925151670969781751521408335516350169602636742385582865586297320624162706050500860802344127,8377990916199488463988299638410657650599865071033536219948284396046445314899262274525654157468866,16458891953818143569227199245614054489710503118,186770164217064526460952284630459393319,1022703970719567830302970860433586187433889190385769472751336116717484563244713063586218485037,40891873363220765215667701577131311,223313372765530425516883862308379989881487704802446953259752733199667782742186593701963058,1676351158447707021379429871965142916111817388424504627,137754246291051006773520417238839767760626071479608,14604592812841521833684405522441531,1959753452484174369766646782373263024760879970634941089270694734807781652460841269513555125567,8478221253777267487731376795619113160032620405563572586043870554491299944487199286917276184454465,16955440185880125324291196458946579873717628796550689324037249889945461638046128758911762560034114,8377990928633237159253974575475105912192313617613072214623622486417478946800960432451329189848389,2941499085369934520517666448711,1210125705284224375480663123218469532358944672149218739282910072240533063888846136573362808136,568963797081648116695934419679618609919329201882417828011740365937352274397563300287785782395311854036297,70000401183988497293917080014895384555228078236620044205102892924965921971277184496442645099248198987,29938936276056856999527197572900174,167496358476315308986971961634729796943,30506011845625926320794541882058065,30506001937269170889530869017257298,29856945022911246256150563133105491,4660951428153585317344027513831940748237667040225682192013075976675602009317081555334993602789807659312850260,4242378712779976897796058418597749746762272298847485142361,120974352615259122691546873347147605339,14766832277794402794091112162698588,164838876476180696689183969887014921565,218001829662727834746910491611632870756,41383068744703958960047194334279434703199264727699840288695655,9345965986122333513530893806475782862960816317025686991073387451669890180778162796262674349008232,2941563158437869562961677034863,204721233283988656893051901059554649456,69453588510943373620109182090459801717439020932456615176403578248540488343831948274195394078353499510,30506011845625926320794537317672311,40891873363218994328232229829518712,1034939117892732847623459378064117247209608872489315560721262399670571370331761884492971746682,312791456391235157142998149942989975906019643328809220122508359567771511393615384688445826047732115300833862883583357,16955440185880125502152369428945679548749539204189874233087315369669574470269063285144351859123583,9345965986122333513530893806475782862961012518363111899901565773850477077284902512749265536787840,2069755882065445007586958633074720597489623869034276425559488824167750454290276608734388135297,75275051295154907750697547669401658023735382812035,167497332467755366648252224447805924741,167499928754838755050949580065713989009,74124259742005761284287225532232783467111711054925926850733459,13168797100311467401855676464353956280776284427941039941016,11062160635715515454204371474786127034823484825,980124882026183578412880335027730003830170,140912772552032865212322556941645161884,9456496089059172862883842097022919493389165984,1463414912705860121231549644077213505406232514563192592167072119726416744983034471893977453455734169477117484207958657810609328981361937944258011,324943386133171890069248809149766241224756779919243433730714611280587433679496906982981548072682905881830523865697243685166622193,2661936219202944123447286244554885595393168497513876097803872502817697097437818256509665436827311344684472142827637770517293146678778,4842033775645075590450298922505464761872491235744401494958213552206189998637159319434366385005488487670306275581487064572,1643331450706528399967176306953411436740063920792413695]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 115152374783680378652313010774586053430894837050704883309691756790225751218792190935749071820401564174441943779332503177400311825356331637349712529124731168499476401404257707379716348102707120717277088228123929147165694040466486321944213850718264011201063551270374561290788904100601043474907930873303128428228242821639019467325373144005032343380226623485853802441458148121852977223791910270084381955425374594436255534656966290722796080349157087039616181664579640453045245230692213183713049173745516093524013413248289588735102514163135481801740168215962788201150322089377482372258363027319744718932820772472783416454046726752332617483229434653441724182119419117479485488667480124754101407337233452519362498495545235545457534773691693908690008173457149170455356736684553667024306699682619984289612308155922681623566631988044222672041721537881151749805440369934727115510739976398023632662090614173853282357944160314628656221564516605438667892146912281065510485568141495701414063392156676014760148314720952051207644642224748507687951322186625048828338875373176409495275196057829572456753945392558454471468239812186900440606378191615117139105037970439646168353275594221590559219874992192229647314245843479067114713599387990941518336629776081733352225291820386112571664766520573856644772470406310666872560510247635614032012329480003943709727565127837264149857393662184431594479761689361423567833989161591603419634752854340995752132793419107271203930588436798158250566232369920970767823295446104961591474352665991045164859802031724520010209263086080500185202455977535391251904722499603612727254610353625535334539492165896457436923367325062045016039923576334303508421386202597677527461161665831155882681240329218927512792366504518689494209376997428812924450333359394669991940398774135691940326917732589502863393675489889956950152962625797989043113077311675059872573623475203624422833926356604154630729317335184254832907061206215030110630093361799118530310035783631056959621369818543228382582177917857487423237076676213943660131501691509123935404572335002742504847727921396094063800881218180732057710471128364599807927696575370172875058586597119596340019287418541147706478318562327476584642525832255050557996158165165515041393143632508869731144688396117923284869951113880624114145606923302320390019657947706867594418250013372815412767649094381403713458258735299526435558484578888260972815658537382663984654433691583137414965601122321987501548539254073687091190455490121130728374846042700522668853451453295968926257213435165764704582447473662934334228340473519312784313147453670198476590712480238689165749822782461288700257276788301375880592556231234335981600405503975086557660462814895141827025256337967970015698752803473712560696503929810674182588944367223364413926428472794006074639320007683445401342976628507011701094600486556104774171387842589723778929376775697581189861766675717309086012628901440192349182606194975498963627409296599689295540827721628942745398239282456710127611606850985307233677631717430941095702995786348875146474941082020701456983188652171619833029678959509773671124581542134346384425473386602128772324)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1955681867269104278529438930623805617503112527661781536410930474690462264044579931233649272666,691534197045771148855967809246038168741752,119640662023906836391425387630265149318,38944762012252443265240331392657287,142244109452965616149556444025493104521,69453588510943373620109182089797193615060478251919926525456411908790413511705244162688348946291599282,20122250090754181502035651380160437,30506001937268728167673103746115510,56520026359272523450855104262802353291735327657032795961652080691697543314855066998415557944863766511053745268669,4697647403001723042457870278401165757753419545381829672886765691334965460720490599529347160347686710720702402,22827930715380071672486236201952221775754244666750601587876062468018324907000812644304,119644637841643717997961270835425093586,340162675419709214986518228636939320081522535057914508952646365263978549520347,70000401277694639246674040595879732728652864701090090231697369005979293241370824055481697767425943517,487110933148297466360927345845379636944031776741899306779086989282,41383068744703958960047200320024127217482265823738035722889190,81210061148497452391994987119030365126783873738344519554840569782889057852581616074619994462014777320,23413069408379672119346902717136402996682885431691668318639442834780956671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 67331743430438235658047387781964543816487211336897866880318518838839349073899127925470860595785930271804274017117655620935458013797577873953372866476458278646660651739378890778713319947006457798312460335458707047908022707318289805453508972469848433637057372383186420362275472774470403153925592800948177213378703572408925652981208721512719410835431531832814957321652838206609174824723559007253153981014867304570414142304462775332118231269627508642684906357375672606450569176521150636981056817251798109144042728077150104267914538804741249470972743915149360552874298292187909494206458311307523165750687508176280475294746317476320325026424060962376961428174115878988989895509587201455834706431505868709501774163340590049970728355659420300809985584481989976430186568097809919042535778942972763103663599674568122927146387073868232748331112203624609189658196805975654709710077786952909922756947432602285450266255489802335693925716410068133717511793821538166781055611726734598012339759358864671113090941123157685278922147857495258507078198454890805768114417411362002552186408847222866961844318640353376353584761686364100984863755728120309577741148991508140702691386420755744115241242235959219109936494562425358781360994082213853800288398863382088513804147521723251629530884911898974011016421817884997857666417040516433318780179429364714254434211389168795419461629596860114400858884803343629867493557542121891072031355406867905546268274853086299180505267267087422986940191366204131276142441160497724518675376592529193610205218576384901976724759557842998318736162368811874441147892721152837921126132485509994671801809140627061428194476498506436253506688467275403136644977052342737281997177502320565416389145450278520414479748525984452908713015729172437957722279573520933519659995080393187096554107686819623879883224703375962740828234309506134923513951823241707618735653328938830361461430190212791880338357081016225696882701119368294468524417604993146542941356035495742203788280293213894688251159393815205836901068250779602368816868622622769193367002869077016640914732398536748539637602330596035995880615562176932103533275307240435777009362144719812211967940698322626259436726284111377051808519652811486000227649237046749631442038779932115131537745456113806703585748301881998206087865237932794807194194155240043794526663389934830037112587534137848003663641365438221301537241217555112592924526370613800672662529576525549513297213291549738517565388307551508755460063616148197792141454281946372416164181725580430675812806409228446179741142690782430899754932722329034520376882843801677489345063512926400952593412103710779101614977763000833709555394054451813862102773920568721554966492848956054302721786087114898400734425047607834452489019788080647861964194826379498966701624936029304321544900153101982441274257786285575465974007590992232319442745622968434520506861705925924)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9345965986122333513530893806475782862960816317025321125031314840791127026186689380373445040253059,285802113053397515004530094914728831119,74124259742005761284211008263568474283419409263350233081948317,69453588510943373620109182090459801717439020932456615176403578261833011948087878994637649227190216932,1034939117892732836764085670122618907694976393712183544234060585755710420944176384710325414118,42269215117471162128203851665418471,134831242885678234715287371766528706132179909978352,341258444614200906684619427034428554374291904669002093,37930559479656249829799,36348544258338844324355649970383282,122494518809102445032147735702728617406263701567306507758999093462364202722437011339892305093221001694,4753999269073784573876480518623,38944762041267400769710189517482464,227315350279694818322863526147483544034,16020925485314092365329249553257350207008542128715622757020101621578409785451035266935491024497123,752565600661919039534110769175926292600540232502751336696341123153088932496609290189496775096310862200040999232437455127322975279590257755058637291181419007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 315156725744213086120581985196035906285923356535674501472196644467686362864414146479265579289125261135942854666128427386645054399349852791457431073324663353638977622025103485486211010673326403580877737736877282193160219968134372482207151320289005503978691581427851245819488202224841164312162406621390837616039165820076670199890972888127877151934085017135765829499893899572109214777449163072506997718151275170473066130156382312730578667874409174809285724180195135135397493868798598133983769412039004895235464546428093903195877571251908597068146048602727729179695606431876468765913329022587261752513501239531209462626693589253657523825294123442520572745301875088708025519276107323077089682770777524613115646688722674553456439502852129378791536048242251714294144210522032963250069446178543480656126343824293112002531811509318557242967379596114705291409160838238103435884448349956776545626316358044950174355041014333681176381487509803676684635282127632395722668132629054189588331605391118634225282157487051536628564139444257627309511429287663677388827652267945228344226583544593339377430596952687948422851365300718432169692203780814209308480643873920183788689155052120303221152665761923657050700168670358792572387681134501544838164109633962777952128818337617412497153549509180762055508430887797092879955770534647398282640346579205071254595222783826109705587499577931009184822050886504632175949698306863249861826152824939551775037210986691591293510512622573686388096266581795229666998872924568750293634042528670988116002272142977532143347756440967068201779346483227273221184700980173101701086029803959306252185548655211331964275529863310743179796260972153239774270277703563177126151494975226374587283732830503317928509098220062549763730098201064805080582585689478581235609168148997860132240102092005656437066799146526911644428644334568643672821643977984889934065237746290534545990037899651284742416445509470086606927031985183647569791900384388740251671203663939683599070348746767022028595814656455645065669813393340282204782830128869020004084093149368159541007657041265916201893753521917117557920401768032198463651212320811602851333741783006930307381616380008186950897134207965138086881940446424920361439579777445379057182257371010958297955793317325036584837291875515393281943087616572382551540291885895692974915873516070733984226853304565712158801357467850353690949488404587159360952549737964013706195850751433489877964824198727841483610493033758407022486075954094909072493243184988533739915521301420785083454790736389139044647675190170775933944706693407838460442119003871514363233703514170171794042882852709222855991843126531570731325437177729977440429147715815538225238172745546192137835016269771273968754744178401327643893406770494338877649840188840560872789534893138201926892087504052664646461382083859891525208256253399187556873605795945955993663371896631667831515840247512245362285517849664057096150022413000491740401096396267938)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8478221253777267287610984141820946486213437286611319155939503406834767271959639375567179929987637,29856964834787577992538917440105015,289791500822561956476607513468725766712,232140616978426982589835904,63216369120715583533289219663243418966488380451476,1210125705284387412555094352884248242458300140485710540660317772349085671199897240786123729562,47371563053654512609947,2941594590952405942802891418270,960866085833865469567835760890771610971916631667747487,29856945022911246148011396324305568,239227716367697065296661978200832724780009306583819588440239638296161094937915212234336939,8403947892784703666673666245490229112391261670284477631478153821097281101393821931977548925489947330551589557,14274088619341189057571037271926930844622039735,212690516020836410021160769756261558968,1034939117892732836766515152257948016190454262612715584889966426354791275635081740181162797754,348932653486757012514218377358037035708,9024291617547050275415664132361937379975825954274064476861,14605058280715915825572039196322494,16415090826825213277970147000060749493430135507,354249403002612062446896464730129771221,16815676627818772847297947292145712084952394456,6052921093618581201967283379500896357452540337362189244201249531013853,2613518133952963354961952095081645950380766,353584464723875827563219733036420639456,1034939117892732823194700212624627256617851231275795795402769789344621973162905382238900300520,3169277632975053034082530241258,126335341539640234997758051067094362692132867939883287400771805724320100948601860643728109,29856964834787577992552119096748782,29856974723800044570442618154560239,16458891953818143886143477998843836195359795952,84415795537784845691319311970782194417,16414960158400128809844706424892042843464674035,2285679207240564493511174218825788544069860865724661985034406731637980199138980182455073909492,14318232739661051417947862645639503644707302134,4549891071638355204385110300131858758770993911,15239476685999379346874981880074166866842404794030498721085512528237016909418154011384,1034939117892732823194700212634500886759704493880912712603766939785733909686028137605806271225,16458891969774072380047696784783934904063863546,4242450553623844499684249593821051231146172468001484417787,980554908393378670689491462910,29938094468366481395809177779874559,4549891074962398828745003356770494242674027264,111663184034791151475780193021287574274,1257866775377427699580484561669,43832922967354199550726,103084070368144539497088297102150925013159720923305220712688372571185233701124604455968400196080085769,120540670731,16020925473377727607465551147184695600725248002031662535800253958455292914803752287450989515090700,1034940113996222162275265922457660810749517063755767715052767044356801245797008453193798101774,460482200304372600360749500473828562643070208407817340100705598165738417597204,8377990908738789807504113532878912571438204485301449607433066933509375955425560366277016915389233,13350941678474222080295435241395532130266622807489276921563472159410843145408458410424274740423475,41657524960963959850114272443703956408225908239156,117293223368391777464451261618160840777972842605369,2986071226823323243192180921460372912413945661773335305059156952058852310151807445020699994463131842457464520713537956668,139265745671426259182853904462989909394991641000290529802908224475251540931860942456728382,25962742190879372658496854553045824,14274088619341189047667516957643888645429046082,227085898607960035605355827213438851593714609343964262104981415958286275029827,196739374185455022580409655241545624389,1034940113996222162272726012380783053380517905047938922996576232048207088969345244852880780102,4437049137593286079607744146248,1611692281590177662325123501533747587853130,196739374353869270913323656240739658571,116933333969643020678492308591376843844963212766034,19914727835089615872632901706676415358532806592255029587138262725126003238036169665372,15239476710427144539517486031613708137841765765170430125075620979376455327330573003614,2341300876746955265890076960502016124562299,244591987919674398055284643812219464574,196739374353883776399719432719324949440,30506001937267399713873821238078401,8478221253777267287610984141820946486213437286611319155939493437624798885090592597014227827403714,25963197756447100751516811624721348,116933333969643020678492298917018735798749965331406,29856964820279729837040461594143710,16020925473378152581111636186709206459767205568462538435347780249171304085077929620251955435776992,4991675297235325636392900668385,244591987919674398055266631612733238243,13070103765463135331502226614322835946057890073998031694821,26611551472500956498200073198611431,26611551471292030678585439728970728,13350941678475254145381035305438532668806149956827161250884331936852446488669258705523520651242473,126335402425901581114023908325016468043992532924840060866907463899367515569009106442365945,29856964820278696837386727805332475,27748455844689161159221699807063039]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 313202228311584460975754428011597572540810734201346534976547811042799774913023805066174008706373033955422972799378777500319398804550226413594372716927907804154545741412211836682623173544303576791315236365447124127102289638474480978130915315204377450844845591222057238170037369179598567932174464926483242520910632879644912966077528949417433052325237026673780371386352394115521966396265607910681528460189547403201930143014755471303026709237935151265040127469816716424466948218921435274118670613117140599122481606124055975561545426017669339404099889321042980021113008054559850625179604842626841098979568717488224531082924911530561034100809532600197376773863487619067257559137050050934094505507536169686506181038394856199760063049502264487747739514576830574633367081749351852025461545665070349012618979598704454308900397239438307883410478498651819009028365994555049875521438028801094805586197022117000314519873338602216624548304714427221817535566535480241879374269902930876932420950838630608953010551008878003952275757690390824052011623820498128941258462047409692556187702396915693278422551997470205062816699421491962086313753377844184374719773921613217753203522510033460166895690902961480691293987860429329345705568066856293472211963959218212626186407690099660738085821441032337873775109907609282411588825686373329723041555026418264116208731554338690513363165436136595015381565735997222896372443267468119574345293712608638897575338175615132758528195626374888185753245728979435242354266022657175126116114299271537172063339725289973582500209620332456190010760377384797150252615578156921917472437619823352621919720690064321647623535214614986050892863763588051849779046192970697371479173331248316335355522862275779405966079639576174823603065087239125635642987119761465532335715002792071131023907086668581389952116056128773667382529725634656158715650610412387526423326907901092059163873353534871614951631606207657384227694407572871352926929760414876759034479169049582814165701588291018361978168877410960566871822738728549154894081776626592357551897560593152579595565179075756096447915727335541483803346981187942166723279278412079657533737162395750582133702093989426927781497119783354446411980350134834149798288032521447818274439260886415723050684062089081390427791972179808745395361882084136476849580038344477772443497818262517808986106064507963200770077092800958947691118282628022643124977144379235114328062065014221249733538223301462315242419512131822472913677911643164860688022929033390015096621083085441823439110234436300680020196531731646323560805627077309395923866313502415318663427687649453316459892583869245737588169084476875783729360254994117192391353903057123123332036392664667967180819769360761249322999111643714698857093231446715256466800608766674281248523969714719035003582597986089392999525989602168164298839689748703717654096040486726878462196001546768361086616121637112347498931055966164590172981635483223666729870475223678295110079909213743367453426616799837669098215937730889935353754456359777207111952713208706325555219852336088421202470917711919142666149678587076535728258501402443686387855368956636129033526239661515876364072241467203092017700139127732728795946539333086706454803579319148316466973)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [44284988404588264217766092942821004264057683764279606327097794624690105345,25962742176372262967249692041456643,16054483618476421393403390928036129530276337566212053182678367803233178576411896603482368977775760,26611551472499923282298785941794073,147720423008328170834772277461698940638243812604154943872628739427120419167362589927779725,16020945857664727163238846916718645166227316131171208162626896578022572314364118010558155203915151,1210125705284224375478454496974465847611838320905093613579155067230773285207352771878773173753,147720423008348072821666791123565459284460466367879136317802190157559336804573087703084538,191473485347720280562904939814579715819608721894911]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 956841663812846077436676303578914698171306328399496425896229203361668723369324570653452022548040766804671908143378104232286230553540006540611641645956283750327279443905874033771955299190510411581824405607387801071330758667769685726880879388265893603946510273595861739051038717221237295905320852947230297189063112859797530695031731023542162668644068489369213184410060217860160255877447236157938617016972621791968955474378443085762395152125590905392264317907134444441920474486237072121337517814796434670226339286599670593378223971380676246177758156353130165665453587061990439413616573086298683014338270177753121124777854127292358944878785976097591257281639245195191984688520663313289315561140968804761291301967094486699326377396308595297226005792634111012039742078683708028339483726097625165617643372333142183945813398082853848853580839830650778533646870694452446963442421057222971309160191461271863442526008681438796528289926423051223053303624367604223983640851255760348546672303127295813899868968195842123172733957757247867431896064889424825409975348036378620517553616452748680052031514082394299510815364777491998956291634865589999338611792720054831743195088145508138514986818721702885166323432590625142373550775352926250629040188126405130951920405450387458055092873843770132711277709961699650321259539886615950708404354901548557562957263432538587440890865437024172915308372543974944768748688573941617888453469333486831967275013258633512935258938748426114056943586587431788431149398462498292343534835178033358591717692338217165060944224754316597003529032103666638154215663681253412216460955631825734571973108144480578387163310933101230263096769145567158000976600301803541991470516455129870316459343426961746668025908545335371896515122138489976180337695494471257126492900969183828550172685860446369280086403594743970190099648420677735856312909614612291228101117815180608686235669862866734373644238516035830556262977238491303153607463698967858408968465192784655095000368842849501411651919299086753057348880553388442799706308748076829766565805524101198700688216978194969789827830330221789187363740938241553588323078344767829058377100959057388958968198825894578821435059465469288880312777059415821826292799189823261554006362695182574661923884428442471160295048946582787864167144035853114802961348747203211767447988344955331721696835125179373195681199907214274527162679828562466516415742914025827070486308542174642952213235050868834976691425716722514949522889587546576024440339255854443503121816297321464270746849622103474080683710615456557898472682229717674837548678668657646701755140307055287424325727740151716930043057343725175322507826031792949406267222689057724177619834411852282236568302798883295399219316449158158639396021410273852037801789008359721712234936248827979059644606253541079945728399773846523159431844342161094760110864681407505038)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3248500954916242623680628403769,29856974733472189105285956805897787,8478221253777267139392585353966669068710206197050087229573133083965977439077642970810431505018429,69453588510943372405904059219694953010874009166234314584663106223849530609457003071515154941667814974,69453588510943372405904059219694953010874009166234314584663106223849530609457003366825209501499633215,8478221253777267139392585353966669068710206197050087229573133083965977439077642808661051026026048,1034939117892732805101633954341634407801538842413117593588360042720571711630171148073660689985,1034939117892732805101633954341634407801538845336745414341630984758022352774583974460527849026,126335341539640234997758051067094043921086284474257518748579077066852596006094294262853187,8478221253777267139392585353966669068710206220998618434286641027381108029174540291592896305540676,1034939117892732805101633954341634407801538842413117593588360042720571711630171163469507833413,87498507212574254242039481670058821283195688407290729375372947955974946017812309877755323893917265478,5541661620029094420158990075977735721373468080317459100520730220442295875790335657686559504843026986422087239,1034939117892732805101633954341634407801538842413117593588359961670168714421089272333361851976,8478221253777267139392585353966669068710206197050087229573133084696223417807763208577031344336457,69453588510943372405904059219694953010874009166234314584663106223184916611564545135063251411527642698,8478221253777267139392585353966669068710206197050087229573133083884847800661412777457978292940363,8478221253777267139392585353966669068710206220998618434286641026488642388904504000324428846181967,291109219538546921698262132364469746597705668624733324635366048234549627721398206996479988615149738148546493735687307534608215634,8478221253777267139392585353966669068710206197050087229573133084696144184808807796033368566640211,1034939117892732805101633954341634407801538842413117593588360772966550442045718969235747745364,100622011561272325788274495032764549475314504027308770694019750871434052671852378100307960216688897623,69453588510943372405904059219694953010874009166234314584663106223849530609457001743313552836755828312,716787771085408290750787433841121863951939079432525655044883092552628390169802317379910006373061564149338,87498507212574254242039481670058821283195487441925547544260397389482816112159844408534942951950888539,48102813046633797368467051790552844775377182217922561360917973354013751478451511945995785600013088687563793870428,23139521292803225176230100143863371689819127199527417203530758989356031799050602944836225984030386543744206128323515631382109,69453588510943372405904059219694953010874009362420682945452832585742847405927009901129826299000499807,8478221253777267139392585353966669068710206220998618434286641026488642386486652361095170496769633,716787771085408290750787433841121863951937433124254085482581175414643229590813451439642624743696739970658,27106522845538956530193931642610705800309435891993192811620932532777840964391657523899749255806711028306091726355722701745763,87498507212574254242039481670058821283195487441925547544260397389482816112159844703718892321753902692,1959754944575315255225242510300888884975433680991104957868591410569570922682404297332400172645,16415090826825213277939922969126644033258303079,8478221253777267139392585353966669068710206197050087229573133083884867612539810693381341982076520,1034939117892732805101633954341634407801538842413117593588360772966550442045917147410829782636,29856964829951874786080820175351405,1034939117892732823196467127110664470867135720344322788891454791888709320151850511928358186606,29856974740725743986936139547651695,31073342830132589419265983975652082604006300817027538569427905222929912423193163823969330887156632907357410273527207538306680,656327848222774820299214448934789833789950986180713504780916367309115835964476763315283314730175614834041784631406289,2923872924840597328651607569360796778835668,9780047062378746573615289463621226456611618193698247661845773246275616929204458317886043958675253533488557786,8578357880239132882154446581098043762402354875745694124720833247363226973654906735310373268860635,212686865177187307444816906229660823260,2562385144524212913064362716385295824963295772145780506618071172532538327724120255909879200821496523224785077881094123230,289791906470754029510015992413751488223,126335341539640234997758051067094362692132867939883287400771805724320100948601860375293671,568963797081648106749166053127742490682246493290462842865769705669363947672465442831302699301234823769838,895967350459632627595564978560473142053508123520833632940934193356152831594472896571237187120221982404440,126335341539640234997758051067094043921086284474257518748579106777413538855205495189385050,223313554942615740442390379180015708333513147436137927093715301317906961635236400402116585,109371014460404373485912725054452295666077717536665134555519839193970860073537665880366916077162180586,1047162827177465488579187468145719279474827200655943839232018836292182559907779200078691020779,126335341613748987103355130992312277241242334913096434227133479400875715957160029622218732,126335341539640237206384303298904694411358792880346166431002171550857174458362473417388013,8478221253777267139392585353966669068710206197050087229573133083965977439076019333041982883868655,8478221264719592908694559502367287537941144984912495870873598032219857210669385681242441449058288,69453588510943372405904059219694953010874009362420684041579060583920766215532845584194310942803210227,126335341539640240298366666661077271143216937952713807740742143562905006136943952686854132,23775039039284600272171848396552009988085755896,26611551472500956390102677898506234,5405882373606965846895275017412425221285248871221215504654762885033979,1034939117892732823194700212624627256617851231275795795402771411967134676752885665962790072316,56211206091842358442474304257059128933864614194678479576634842796468252669,1034939117892732823194700212624627256617851231275795795402770195022558457652660229127712911358,15421794621538114623749762093151167320817000480942784106539527065957043572827375120383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 212960023138276056454843374298972254424323231218212336667379323980275020280215058423854133220065460205018056584519897808669066208271881089569630211715614914161593466617247046598867336488202703304988421215541763603085092499431829707583845887968505554705822418390062661508363720343619775632999685114451383516401523492289322054388557821325887256972524274754607349564621340166884415107578448165659556063879600896113255013784462840781142109296829148968606981790679420202851516810302486255118228593540134362329797670262526883080223998968603221074081623851774626397810928417479020676310314298973936962593571583712901790935715577633905164896709269811646570870858889186942888409642112128556482376898190774136066074960176430018752520726250727544302787778597744351528248372425398656409187502112394128853850210675908587765337157895569520814163050354330104277078781575906274406217646065048614506766566102947588166112877836696099778768137856968793150296622561577203535059506538542058863073122571856058137457493609085192885632496877129248382290050018724647056449610486518990773461356656642061204355393435818815949393316299989179932074040144986668423728122675619518254119809121287382353544245708534731760528701330720189809960326006230098820486810335791320162753846957860679108351507885359226971963292982957816639823165776868869949762920107671383845316952489066890435323079082990985148752315725719311312654202585476493051847591690750763044013326529989282367344654010374967145290965178964037999459657767535830781889661894409032803027438527483719907805486391088224787393071933522093669717255473947695223434345009790589773462209811896175574920194574538766268962185766713612930468494284268422322781477281965946839937527867226943030416556435695607031761872585355115132867198739124349036821292389465308162307847604290861540724850812073732362676399097566591634620682905104976820509922858279467771619824982465470700715383014662377828831497085229084726660131137110738069685381739926097221967195714078275584663572442826278013995682292204060251004860970853204726605296181703830348727098260864853580523641993224805739574266154260128569197511099547856877496758731709542671516621813493734032977577396869102881996478851288390167534874285907440861167310941972032264787518380821556581630222960838662252740479909271581172248150627216087979659663046921030318390504064282874468546399301953881709413013989092757890242961295308221439813986893680196857768674802630296067025370009469301457051239076917563086612994269090829686300643616898115828832417513875366050913744024009480270261220668439391846021511632558609486696891631645146941904204502024229727374730960654704171249665744233433012338478072472390412627232954432823852138193653513665726118839695921925879778572879259255468256814500420831451939093299093119332869066725636353966627032966247327679791624870954437892792790041283055988353987431986567305450568573667020751539957138024032260944610978024334911452553442309878340875474553890997227626627756376989936084630786376215179334310438685429306370917455829974652788673292281719279448363182125424754254806927802400072252260190429244300776)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [109371014460404373486016473861783233818872586173276084334377810884867738229968889478063414322556678146,895967350459632627595564978560472589873344006033023100154890908494638122620507850161160854955710329499655,69453588510943372405904059219695128257110167637995952498262898079574407835507546746205617915324117000,109371014460404373485786740546932756598328628359476761833610131024920594272560695267476255054305013769,25962742176372263093370275501617163,109371014460404373485786740546932756598328628359476761833610131024920999950497179757231101943386058764,25962742176372263093368073793351694,8478221253777267139392585353966669068710206220998618434286641028111294586783070141160860818714639,84326733843337401075577005965393463481795118502769059101245112537268982527471748336329725730865101340751758995472,5871925420731664717830450658026470309494284938711250166127682294191131772271913049629790697493347532374388753,2003795266946496588842850656000175609655314,80118145535006691931056451285985087132562376242762879001576704993788554189433246984736369845588265168163769004051,3793132669693919606843992184527842114746862892703556954275867336660804002734026102023850253366682438756399377409976152085,3308901714543329654564688921217127172889335436034325294387320865817607539598591006335418610327967654822520962689907404822,1022703968351903052673841983992361574180233052756075984749137500917387772592026149436795236378,7339764534965310485278782830094778504527109867313804588606528278062475753726915986967228754483400580249268261,1137860329527738860063260741216809436072076876534727979340715528356566196816655424888574401697464971276347,826535263452120697068102105588975633755144298647174604536616897014383838579618152595110990473404809851044,2896598495838376544081034305819939920326824,16955432036741452111547421009846457378071589486890066149668000182428072303986637801227026734100669,25962752094399687247799226938994880,60127351070435823495403788944136425509086084033042916118771126242106136506358096432307164894455589716471710855369,29856964820279730287382827313312020,126335341539640237206384303300109971528284239975697352612764519016813221397220231640887592,1047162827177569240103929191919441121229858220783614766377277728431946964935818252769076293929,1595471651815824086181754016966977393485680878293201194,8478221253777267139392585353966669068710206220998618434286641028111274774904672099130112640921902,239227898507728912991362611120713975216727744261609488602382286532806233237865686804574521,19489279868428106719543634206203935644611176774174054420398931912829676967268108579151,126335341539640237206384303300109971528284239975697352612764519016813221397220231640887632,69453655358316969601894529224678475427298580316350203445590030300590305121277500630397003555068293457,573444107586118451855873340334652175448908323352640661664148566358672803548056823929547819770594789011794,573444107586028821276325407126311097608177764523186094702344578509306948663487400616514927431111728542035,573444107652876194872307118354746082323330868216579806734638675454048312447323489158479947258698661998932,573444107586118451855873340332843034482516806448167963979481614230872699255399744842616177620858727149909,573444107652876194872307118353841456626164335439833158414258301173944640692123172251921684883636840673623,69453588510943373620183300789251981094968582095214811853572230168990423622643872825406553192726114648,69453588600573953168116507321299283375559156097683045084404384141980233278542825111539343327305511257,8478221253777267287620031834625485973506784385414368444700796633520460997878828443844382640157018,536901790036151794992110240292422195788428677438304329520545693232914648552154219901678378125086537928826122076795259,163634766573441343384014117099202848469999835124974853928068949025983140011824362725421543,69453588510943372405904059219694953010874009166234314584663106223849449479818587136505734268488626664,1340496007769631484999635021024437924015787289316660337675204713965848679551454887417777074678,397747368290381968579867130,10981612185891184889308701377542344166169068919004147224893533879775570645835479537780847311696383]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5774466049076542570236784448610346227587095999357014085082257288717622537020480689930731167877965665290069484970209262568122618866166192780032023741490411731247110092354826452962211448444222114819811160321600873642113690512837087787752648205053317643692467096196353109032985525514274216162539134612194071694831469790696078449449572086524978257439180517184197608383564082669196588805310996943543232130404436206157373883072879179744814639290220872526228647071684130900866134664429637130388634449250437421866104689056375544939134460357533742030993344411476156044882925961340731500594116291978810109554052502411904022257520457594123759924950448426733262666087786871291185000271362559441768473967654985351094610305926887449037504255334579189001486242444316479317059686486737635216851648252338772019939442131383085126008660946233568661156704475549919595669864885087379941628391738268483886654723055362142428959654590890476161867379270068790451177060954444702563513338718526863049112435667162078971642199302749269771502533561829494677240817247383903567136376186455777923344616444533188659174383559597186847837318236076530386441663713287173828100448890922704860867025242428866508274433810550261917673897780465914781778372478852317073520912224149318506471901897472455049912976622447586684569909822008697062316852412672833595565334598684468129689166063646707722082261487852793152403358422813947486395918240987084604140948082999724349897013652758673234111976516130837205958960678140644431923859563725014130287197367993239430133208889669433731773216828632955662422657042239335768516082940450942034300008756330643929588528335225599015301160898465535256627394952757338204030795181419879859272766511044353331321420549530815524707707709449967545472879293626811794183695564394373033440016178199748411534320141552280090445155779671062841988059561666605737935391529236670104659182766880454016597259243386787493037735473119722887698403354240985791817046638343471044870310524742299624286093302736081126482916718906062347594323678205064712977776355834157745025151685808770356192208142072935997365933960322374901781537256231869390100511808744651153700498119708641542622403585861259460148603465982356417103070820964400280326123634536442649583015992048652441755523108004430385222737928640454491530839429588624669259964895706415367503305542327034262629766056608364464063453125969092611036919205833850564900281336120420122427899964235061517206909165661155382066090036053083584551281148824269137512470525639639243469725765868262359352428935189454815494182000827658904748333501824925541286456021727891746066511438656341418868569090201527725637247170726707906955904286765156373214598313873133367166855886672702084198848338789406061500230574568120819190511030955737757061044509357397356444747180662874890953634438827747064480219898891304132323263276222282158273648830396270625487165512559311085100104708471441948811054938673659803737054832712627859239020283690879757159861183941384335829483539760982975835036935110364342596117188163717150647326247464354140865753491568561557298606531470509908140052770896798)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [69453588510943372405904059219694953010874009166219340404128575100600300645002208576529494017151447639,29856905399157844589162622336021084,30506001937268728167677502061064797,1034939117892732805101633954341634407801538842413340726266251597163815605356103526221103608415,1034939117892732819577080914912144171715750790072454209218854029139003884439740208580426576496,69453588510943372405904059219694953010874009362420682213676163302288779969941699195666981818225242811,126335341539640235439564206697321649979538233513810986033505301476503059635554394432451325,7339764534965310485278285506873194629319307727938542830109927075046803448874204988947510378433825650233160495,69453588600573953168116507320967932137881500290858641880279961158983353359552465456451320939477578544,69453588510943373620190706959613760202682800118746413230894454903327748447664543556607277600828666673,5070913132336810622109997773618,1047162827177465488582279450509081452051597971282243946634716933111714893084492010930953106227,1047162827177628525653618697811497989574182668992435640609426536400735167218830304291451941684,69453588510943372405904059219694953010874009166234314585198362233533669136557095773753405350302823221,568963797081648106749166053127741055078566440450489344480684826078081583539551946675197132588768341111606,69453588510943372405904059219694953010874009166234314584841528530291610843638244996015357975605654327,69453588510943372405904059219694953010874009166234314585198340453468100813902816488377731759701340984,138898899244985976729854183100190286112071558562661629032907120235359399472134986000211772982815732537,4660951425692861290489168307222454723093161378675092612378650524712197571885116053180837400440331050734957370,145734057759921946728457353467065490135723623539457326836193642490222006930413875658446342910008996667,141359556310355922879712349012830247405017284677670901963342101277402100932015123811999316555962889020,8478221253777267139392585353966669068911171562231918342123699576826049837272948814796812995113789,573444107586028821276325414529766919620288573722683516299440831224923606474199840266580166154045821662014,568963797081648106749166053127741055065079883290879460929407031790256618960627433055825000654044353639231,17789801972646722012751141780647642838833450139093911967308794249294678580372787555962689148793665,145734057759921946728457353467065490135723623539457326836193642490222006930413876691608135023254942530,8478221253777267139392585353966669068710206197048259326675851452385389948360747973169356394836803,145460651419324070237910790688675787465054477360598673553721412621770725917532971653158021754790196036,8478221253777267139392585353966669068710255266842236849237486848178456471482841189338866237158213,8478221253777267139392585353966669068710206197048259326675851452385469176523262237506949938787142,8478221253777267139392585353966669068710206197048259861910075088780556442858813510650441217717063,12282960395663125706576476444429266293373352542393166544789077605750670552558843183363466020893512,5945317376443347006201996926676137091599761531807274464235909391157077551798587764193588808324026442111365961,1075147476746760331226419672801060516599872094593177477288901551745438867849096170829423642985764684411723,16955432036741148569533012064814424795936895499534028830788285156240799365011834688637114389738316,8478221253777267139392585353966669068710255266842236849237486848178545603165669826795049568023374,8478221253777267139392585353966669068710206197048259326675851452304240498068481191280954623243087,1034939117892732805101633954341634407801538842413117593588360772966550442045809061019772891984,8478221253777267139392585353966669068911171562231918342123699576826049834854506717627609354711889,9761699073450826001522402896458809761085245673784901510977502288478863027234940409549143221893728141070938963,38182514079275919691687266772766349091578957023400488572013388823534379178440198764659056606796274830522018018132,1034939117892732825908577304124225586882316121070817513392400837958337223872426839698095321941,568963797081648106749166053127741055065079883290879460928309879711633792699143050718476672046740690547542,69453588510943372405904059219694953012520317437803876886580244214991392150814858029208526147287102295,568963797081648106749166053127741055078566440450489359454865360609209485391940970543201531425774794552152,145734057759921946728457353467065490135723623539457326836193642490222006930413876691608135023254942553,2824648595312893698270275896467696739479873925723561670352875853192874975469598235439764108772640581236126173316778144602,8478221253777267139392585353966669068710255266842236849237486848178436659604443273415505232376667,100622011561272325788274495032764549475314504027284822162815021027942534216302079616526570762065261404,69453588510943372405904059219694953010874009166234314584663106229830813161948917761826896782462923614,568963797081648106749166053127741055065079883089791505081579608024110639696971723063493697343808098906978,1075147476746760331226419665390366805411635587484634436732875449136159849248100072304138266479324387455843,1034939117892732805101633954341634407801538842413117593588360772966552860487906230223413293924,69453588510943372405904059219694953010874009166234314585198340453467938326840184048078005903932109670,8478221253777267139392585353966669068710206197048259326675851452709987730181688874213715365442407,312791155337428334114302089402501931758214815935764221999276266178284716240181796938547348967355495529894695250539368,463028890343496045757323264712871351897810411706977167270003336994727051114993414010338117399485879690932031064224618,69453588510943372405904059219694953010874009166234314585198362233533669136557095773753405350034387820,568963797081648106749166053127741055078566440852469096744549650995239932818702053155274279777722255389549,80118145535006691931056451285985087132562376242776044845963242921890323849368451173633950380276432078113740010350,183527696029832809069959799328270041125476655372306544249050321120772369572461949013308271,69453588510943373620183293551473232910819322070194809017518768913868851082539723790151370074103067504,844453221389543130753108056524690695677325455542431902502162539537266277288739951694090408204008090088307,529502640778130090335826121364816258932387982511053270924301830336446821269117881367387949322690698625062631284781940,199442039594945981619201638965773948957232677982383889583782355362290623796726765763802017,8403947892784703666673666245490229114710248437866982044174988979357988946026857580785816446068376778355880868,898207095201810431807093755287153898686907279321994910790237649821846531728295073670733689741820119069607,109644420801002249976311066719624737628788690742026780963551824736965964167157420342845066066423559097,8478221253777267139392585353966669068710206197050087229573133083966007154474731658103933527765948,493794572662647593548563408521697426843997061690043537275629877713922704976892620717193112138320350889853389566489541,1633830183190573368105799843709609968859372082384996383409553725401966157970039454639715365867,8478221253777267139392585353966669068710255266842236849237486848178545615255518480881286606074860,15239476685999379346874981880074166866842404794030498721085498020536633502138741404655,60277657795733348822049848665907502450733834580010972218446331129217054157300011994981861507146219084107393119229,1633829188361901232949241550181343036022581423713943054762794754395669705384258088432006444031]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16011799764958357841776175337177752740476461590709862620072241740783266223015101119401219972445331005534185517806273142332468559252761879372430256638944111685264693581750897499409778200054206274014533477402511587472452123310577973410516901760262011283635212942754650379437248294196148661326221847838246825190100614508428381211697648533480486817233333538798163976694039977306966888306045361279894967994511241324920758992923003897225482612039432571029764803733889137621487590789279661280509897208242892887227110164238609045057349000018819369047629377215964544828053554787973114929205450104459684942005665164199254080005845978114536995159777501151339120488746321065022494313616082821712569915850651091260413635526025277707482314172528145549838800743558484854264702131707287141800244982887499405222603592887000908395892405107721716011096295130975923248939020629619868051667514349378413805433051717294629351809725548193349102169855474490595920715190625696477835657554943114407468508848252134145895901601369059203347395713617948835095388781760033027613460708480394419655702489693534044588422701775808071992078338130293993569095372545658701785052668228536770356872330322684198472974602718882292013192430024892216223008170184737418510472523220068820789639192560753579104050612867076969043400690225650175247782272542321445918204433681907263860737797833719467791405212958219368555062901636643478465443025247659907631847888575589555429379754222800221360220016439988356989833635551946313150269797076081386589416009656686539436094310728263202305439245853491684850545581742010642760653889038446277719880837358867339207636432519369525078665284115152114884470813683164323091176052423577926254626055006480341688177935788212248638348493561306334590876424885633565029043298666295776915274822668065788545818160955635022753081726936164646945166204145830146258030295658791569367245841095782360748511456653090291069240530183751382215663022959733317477499866138341010611584556851181684845271363206114220719047522568607158106872808300905691305687004827715327686117646297294808389272131968969821138911425547767873044847241865325581026952312327363012367556473005460964205735213018297823167142076242359869305948564947985713963162466089367546348671655972182459206879826878312402895265043317988391148489704505183266726251160022026377001682738153690962773687386317555435308289275908648040152701527210394936547089059686106710383631616509140670851802589126051317624364078813946480708754597571319536597560232423577842781268520526601983686269172772392958321838096426515448840896861071654776822616178679158409774664926929813608254011685226035496851774328507322493868090378332841393108256250447840587437529298846875007503261472898959394057567428155124569051868167893255226592030489415047526375248284438589187833203753912618170048504240258101086700821685309436781989888632717313540722149245413267974530342145021095934492292041692261970800514317725824061310343357016347452088166040712753124002309052316458221021705075945279779409950491786934325041796778080358566335072116908125280391616151038284522225522205069901747663691187407193755360407565096238486471851328031362524164679851587067007714866310253638682713558149559223645)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8478221253777267139392585353966669068710206197050087229573133084696144184808217500223009860990161,8478221264718500142592347085079093277545577970068921915838206235208744785816765057051877483590910,8478221253777267287620030951107564148683439222113281583921147659699003791322164960822572259325183,1034939117892732805101633954341634407801538845336745414341630984876864596545980480850038469890,568963797081648124155965128100293425921742793527164351640528657115541649990994527809127845709551608378668,8478221253777267161629191051688330670156814816140012321600704422944312591899106300596203152323887,568963797081648124155965128100293978101901975304992646243992024322550243764601143169384530998383274472753,8478221253777267154218497340500094163048149163966633587139527950041645846047797789912853699999102,69453588510943372527357930212824591224508660221011747581257452458080693929503956204698582546187924863,29857420399141067405472844320519553,1193853401169280587599522639602200495191847924035234436416278853919924916788505602476177389467740439426437,28337477643101929256333,69453588510943372405904059219695033897296832561686877186678164608710185330810177016579616973497939410,126335341539640235770821063166467426586017092254329166050584079468010400401155876620187091,103082668626653214203200975256547151295116649177945071139587638894958891974788098865658701414391723478,1723345525675856762933772137948,17363644250171410975505425225266654,1034939117892732805101634035226415141235879716012506510763737673555272572946845250873196656096,36601618988123808380385,8478221253777267139392585353966669068710206220998618434286641028111423332547155910801236768699874,69453588510943372952376040461456420904432674311220118844981411906001913134457656925063879584267744740,103082668626653214203260260806236657187173517522269519348408513127107699864348138634406415343223420389,69453588510943372527357930213376771383692245854606144601115527894756090957023168373990233472470463975,8478221253777267139392585353966669068710255266842236849237486848178535699645355453676459781109225,1034939117892732837668711367289151684588744286015638498795251587273118665702712968704776320490,15239491554431203479715426241794893417862797022576824908783006652105652806964779202028,2003747415469280559983947971984321492071917,573444107586118451855873340332842703131279128792361139576277489807889702375480754482961089598470899217902,69453588596499881215299309512747902314591305029072927639178063939410316653950184427799354396603692530,4660951428153585317336566025921743176562390535530107278265296046766118226021408943970017806760716041432708602,100895417901870202278961865516230918186891433521787857137870849430067565914293188379792992310155916795,941986672533550442715840854374029086995966,5239115798283600242560720090623]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1982848683227727236240634519467873233016056727742292443682644072083743584231299042133756810612275316405061060005093345064295338089592668041233734330474115121840567042588385423778946040539559139893695811895486584308656383137255935242521569447841512565389284446438601643725177697231899602618863024074228785601626600795273494374315481488760367621059178740494161654211271861072535986859855449891410202223492600506049401545206978262603530310190110659402650625373066643286633218709944378219178605850276776306935907165534163905336093627178536520828450290052361348313925412957558998088173126088650659329582010832831732165799570171315551756586539516765186325431705599170688866955034345345067541525994004808455977985580824978375783878252727987886679313135920554019377566936851285998528281528340252302178698787734934694278078861791440194813048278404182017288098330783873735761310017320006523328251900477199324250897658114950881281868261079718094382045439687784888436669783750928907484298277309220779184403681813655685040370907005485757410506220642203104516098070022233181073164668844597946672028052384462474346628319512156284375239970217246934754633261452869918606799861009563324016530769449939501785542800385884614861741739552071099699023511922133269862139736887097934105305817422353244048721263533560036240881933949416094144992994425564242081632424787491179671854675181640106718194707457161228849707408880241295309060842169269532671858922137574564458517572892648388997004637020546644121960465996734622944177786331394152961633980867155682121458648917344813955956917719382085116754140592792811569084422713498482296955084291990506036046563470498622965401160919865091845158799561721979794199126841306007641346460996673621792415091900707594604942510014519336743561547686504611808974599368850935771942861427663262858221644351195675058971263547739428772319936265589112065206402558072046472121709966824420335913194244357816117632093655737179751994725642992998428225517598880182286372196340424367058796404271139755607607946987548867397712901554005239226736667498978729139416861768327238076001855958351088079626760869232714578633461031617106059230494873432726352928417506572854702128268593596662463884695862121911506053664722934391202102586638972331508682739953391897407257196895512942630376456383775454174342867223437916467588295621414840033017902699631907659073153099132542691831548251938963675861591517942988190422356806649008518626311117733950547266156791428700531756412554279293323673181172286369669770633840958539889126754364048791641440152284301062062548873242124050106362923422697599903346785376692021944833075985265225952994782457094529834966772493889227375446120667161168274481001020447902654298131150161525881045126094934112938152185449880738791803388411746487424185101743978273481000522267130290400975240706886343762915454677077936509322335783922269867788315444981439060105888503668810029353121603001766907404724580656794989437812711986651724215039572212854480428132175892625417255664740304920103210007833775775070254319668430778218717329939418314)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1882543288761976882781953380511612354533169932279847841688677636293356303360833457]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 434 s19 13824 (Replay.Compact.unpack 434 13824 965745681298606017165382713577421154718429862731643044018311092266981539031685748501176292232720607065631640143423985901733700420353656219724688599934739754092659944506688812748769202929799970851672168942821277759734775078942144089748054893377206412298043915994947944285313258228629147878623452669892197844131504283504930585151295021801492601991668494334974094496855607559390618126666999630019693225879432000835425774660054339216324689538200728635783241240979163797764180331444788284655855076478133073607889091002385111926321692608087253796250457857532332416756062671797099897183048713054765786766729254720423330538086918242546606189768632098398165339115775711818466714000003580772390806338912948400700949127054197971677114838266694175217366395951703089536403719116709169572939756371719174181261115290458658741242984904843830891186117040408572640219654467249845389347841321757378365398869921444777188409595467912151160530816353732345657311339768879213546691979231136894100200412296215142158269375846611146611584990705818476322932131121391835097269507079461087307521730187302491499506814681689949304866472932478258904221300619952554785081980322558324332988444436580357215090596552406576408816003103277564216540966477559154220123976328965617287718246346633498954660246507349758523441125758685176664466345628690904766440045694495186664723205194477175393142115573415503969013098080641888795819287247303485449440122839321274408656896717968516054595165084919246833099544754414272950499630488926138386660939766354842693845630183822423970695599092815219849065177701692095376556502556761440949287548062638747814373467552973705496764091280949067325097786498991289819731687063905264569926126001040406233726874334023086915793076438009130509702005903412315287360180526473588086670036093101491549623240829727439873959152578245215864294721264382999145266421747133193583354868110396778489775274268068789249738831869560777758004390570607727604649668655436170783864630459647442142078093923438940414976747146575040357206968461403552903873842450972323260095875916549576417342477083394904653032521823152465529237941741124084955804892943055285372560724906919132833139348346769092286869714853506134879368659540334090823908548161396638704117699090361222379975957941651438187863395159270845029746789085767961538437666965675344500801017353115987561493563645146558945307025691297846507631002942134985896722131446805743321391647051694229552424366329617235723266181731349960684660527911148601623207318317009707599645)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385749827180838045236801792052216664756185301919998410760 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14257
  rw [show get s20 14257 = 32566525367594646634385749827180838045236801792052216664756185301919998410760 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385749827180838045236801792052216664756185301919998410760)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385749827180838045236801792052216664756185301919998410760 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385749827180838045236801792052216664756185301919998410760 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b56,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b56 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127
