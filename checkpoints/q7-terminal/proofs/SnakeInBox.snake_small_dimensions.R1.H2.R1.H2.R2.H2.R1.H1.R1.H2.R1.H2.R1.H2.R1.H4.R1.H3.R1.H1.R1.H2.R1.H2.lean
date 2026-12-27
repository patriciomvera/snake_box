import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 8246941245443))) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 653673446877058986332691415044) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 668530540958600925356459376646) (leaf 4260111))) (.fork (leaf 4342031) (.fork (leaf 9346855575561) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 683387635040034771392100712452) (leaf 4227349))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325653) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4374811) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325661) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (leaf 18143888220177) (.fork (leaf 35736342732817) (leaf 53328528777233))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (leaf 31339772715047) (.fork (leaf 4260135) (leaf 57727112241161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4374829) (.fork (leaf 61026049810447) (leaf 61027123585063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 96214717030447))) (.fork (leaf 96214716899343) (.fork (leaf 747768374289135386171611070478) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4227381) (leaf 35738356228151))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (leaf 35737953558569) (.fork (leaf 31339772715033) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (leaf 772530199529286403885239697432) (.fork (leaf 4358457) (leaf 67624193450011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 69823350956063))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430859288579) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (leaf 4391237) (.fork (leaf 57730333745221) (leaf 48933166948361))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57730333745161) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 62129454063689) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091))) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 64327403610133) (leaf 117105840824405)))) (.fork (.fork (leaf 53332690018391) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 53332287332377))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718556749) (leaf 70926889394269)) (.fork (leaf 53332690034775) (.fork (leaf 53332690001951) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4325727) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4325729) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 61029942616163)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 891386950410702958152473182248))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 67627415068771))) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929839))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 906244044492244896076461097006) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4358511) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4227445) (leaf 4325749))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 69827243663455))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4538757))) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 91818818592899))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 88520954880137) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113809185431687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198828687) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)))) (.fork (.fork (leaf 114912857825423) (.fork (leaf 4456847) (leaf 114908697059469))) (.fork (leaf 88520417992841) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136283269) (leaf 134704470073493)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118209782161559)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 88520954912905) (leaf 119307817394325))) (.fork (leaf 119307280490633) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1015176725534081272640691126410))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014032031887))) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4489631) (leaf 88521357598865))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734))) (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1084509830362490931464203583542) (leaf 106115288719541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 101716973658265) (leaf 106115288604825))) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200551833775) (leaf 141304358510783))) (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 117111478853765))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 114912724066501) (leaf 121510330736837))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 114912858284231) (leaf 4587975))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 114912858317003))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 122609439695047) (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 114912858317001) (leaf 114912858316945))) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 1148880900271092483464258715728))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587985) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4587987) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1163737994057491022556762914902))) (.fork (leaf 119311441764553) (.fork (leaf 119311441666201) (leaf 119311307448473))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510733455565) (.fork (leaf 121510330736797) (leaf 140202699612367))) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643271) (leaf 127008828350631)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 130307900154029)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 140203773255855) (leaf 4530727))) (.fork (leaf 134706483716307) (.fork (leaf 134706483601589) (leaf 134705544077493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 4497955))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (leaf 4465183) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1515577))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1712209))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 136349106503696))) (.fork (leaf 16644202616) (.fork (leaf 12080021539) (leaf 12080930868))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426211) (leaf 14228414548)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 116559507521576))) (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 136351119769646) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 136352327729216) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596))) (.fork (leaf 136353267253326) (.fork (leaf 136353669906516) (leaf 136353804124246))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2727947) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3121163) (leaf 3285131))) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3678347))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743883) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (leaf 2433059) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 2891811))) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3481763))))) :=
  ⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 23690805288)))) (.fork (.fork (leaf 24764547112) (.fork (leaf 28925296680) (leaf 31072780328))) (.fork (leaf 28522692654) (.fork (leaf 23690903604) (leaf 28522741812))))) :=
  ⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133354548) (.fork (leaf 30670241846) (leaf 28522840128))) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2891843)))) (.fork (.fork (leaf 3022915) (.fork (leaf 3481795) (leaf 3530947))) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 28925558856))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 20336017528))) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 22349283448) (.fork (leaf 23691460728) (leaf 24765202552))) (.fork (leaf 25570508920) (.fork (leaf 26107379832) (leaf 26912686200))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩,⟨(endpointC h 59 0 25 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 37 0 (by decide)),⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 1 1 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120))) (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30133911672)))) (.fork (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 31073435768))) (.fork (leaf 31476088952) (.fork (leaf 31610306680) (leaf 34294661240))))) :=
  ⟨⟨⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩,⟨(endpointC h 59 0 25 1 (by decide)),⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 38 1 (by decide))⟩⟩,⟨(endpointC h 59 0 41 1 (by decide)),⟨(endpointC h 59 0 42 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 8246941245443))) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 653673446877058986332691415044) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 668530540958600925356459376646) (leaf 4260111))) (.fork (leaf 4342031) (.fork (leaf 9346855575561) (leaf 673482905652448238364382035976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 683387635040034771392100712452) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4325653) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4374811) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (leaf 18143888220177) (.fork (leaf 35736342732817) (leaf 53328528777233))))) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (leaf 31339772715047) (.fork (leaf 4260135) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4374829) (.fork (leaf 61026049810447) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 96214717030447))) (.fork (leaf 96214716899343) (.fork (leaf 747768374289135386171611070478) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4227381) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (leaf 35737953558569) (.fork (leaf 31339772715033) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (leaf 772530199529286403885239697432) (.fork (leaf 4358457) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 69823350956063))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430859288579) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (leaf 4391237) (.fork (leaf 57730333745221) (leaf 48933166948361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 62129454063689) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091))) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 64327403610133) (leaf 117105840824405)))) (.fork (.fork (leaf 53332690018391) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 70926889394269)) (.fork (leaf 53332690034775) (.fork (leaf 53332690001951) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4325727) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4325729) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 61029942616163)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 891386950410702958152473182248))))) (.fork (.fork (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 67627415068771))) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929839)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 906244044492244896076461097006) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4358511) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4227445) (leaf 4325749)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4538757))) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 88520954880137) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113809185431687)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198828687) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)))) (.fork (.fork (leaf 114912857825423) (.fork (leaf 4456847) (leaf 114908697059469))) (.fork (leaf 88520417992841) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 134704470073493)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118209782161559)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 88520954912905) (leaf 119307817394325))) (.fork (leaf 119307280490633) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1015176725534081272640691126410))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014032031887))) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4489631) (leaf 88521357598865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734))) (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1084509830362490931464203583542) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 101716973658265) (leaf 106115288604825))) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200551833775) (leaf 141304358510783))) (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455062323789299776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 114912724066501) (leaf 121510330736837))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 114912858284231) (leaf 4587975))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 114912858317003))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 122609439695047) (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 114912858317001) (leaf 114912858316945))) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 1148880900271092483464258715728))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587985) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4587987) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1163737994057491022556762914902))) (.fork (leaf 119311441764553) (.fork (leaf 119311441666201) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 121510733455565) (.fork (leaf 121510330736797) (leaf 140202699612367))) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 127008828350631)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 130307900154029)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 140203773255855) (leaf 4530727))) (.fork (leaf 134706483716307) (.fork (leaf 134706483601589) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 4497955))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (leaf 4465183) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4588033)) (.fork (leaf 1089541) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1515577))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 136349106503696))) (.fork (leaf 16644202616) (.fork (leaf 12080021539) (leaf 12080930868)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 14228414548)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 116559507521576))) (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 136351119769646) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 136352327729216) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596))) (.fork (leaf 136353267253326) (.fork (leaf 136353669906516) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2727947) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3121163) (leaf 3285131))) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3743883) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (leaf 2433059) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 2891811))) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3481763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 23690805288)))) (.fork (.fork (leaf 24764547112) (.fork (leaf 28925296680) (leaf 31072780328))) (.fork (leaf 28522692654) (.fork (leaf 23690903604) (leaf 28522741812))))) (.fork (.fork (.fork (leaf 30133354548) (.fork (leaf 30670241846) (leaf 28522840128))) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2891843)))) (.fork (.fork (leaf 3022915) (.fork (leaf 3481795) (leaf 3530947))) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 28925558856)))))) (.fork (.fork (.fork (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 20336017528))) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 22349283448) (.fork (leaf 23691460728) (leaf 24765202552))) (.fork (leaf 25570508920) (.fork (leaf 26107379832) (leaf 26912686200))))) (.fork (.fork (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120))) (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30133911672)))) (.fork (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 31073435768))) (.fork (leaf 31476088952) (.fork (leaf 31610306680) (leaf 34294661240)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [299845187909598618921504769,29856974738307892275596510602104835,29856945013238511299420266272559108,43567507215594198805125342282715153,42512821916204311943080085215842322,3763488851832612090560235606040,32886730854116157514563312765433374896712696565788,281815159094122286975633414628268478497,43567269502090665129625028923592740,180786691055414826934773596026428461099,180786691055414826935007800800579948589,3169205089899514502266808700974,145237708848,3644650234838908665822849798198,271179793743935201530920368754601496631,24989711405599679413259709092335673,29856974738307892383682901658996796,291121621541477460303176515835970392128,142013272131,299840907490426956338434118,285803329829589708031888176537700601928,3288099320137791868688260272201,3288099321908733349556975439946,3268289863133344097525284802635,26854801702185222375792807223038029,233962301564951795799709967101868380239,3169281252668872079474821173329,3624840776063483376198047174741,265862476112590165051119559366939250775,265862232723678548598829126245079847003,3169205088866370713557492830303,43162096766047774152942870219264101,2341300877964058310528334680080217579884647,43242750948432238402841872903016555,180786690857339584946068513693184036972,4199373111202938668743448072301,29856945013239396743135804331036786,29856964834787577866453521574301813,25962722349988821341376621411569785,265862475835286759219624245176182509695,265862232723678548598829143839681810561,2341300877963929563555027474510490168103043,289791500535351403257753963260164870283,742390958893974578966886216871904265179180665767989389,2341300878207387803441047987334787848638609,29856945013238511299404873109770388,742382188099851375010492620466706199590013440710414492,180786691213871151963536491380830638237,22068687848796335998934887491473569,42594189297145527381072347183255715,34401314102605517420796239815282854,35374632025900666463176820036079784,29856974723800339286011030179057833,370210118897904700382078255612949172394,41945152189828673927506035142103216,2733473160643470340087429075125,4555904682500627811459051950262,30830976061325863755319076650913977,364893206914765036890463027371827794107,29856974723799453788243500499112124,265862475865002157194043504385235357892,380176407275923842260080016913644009504578146004177093,4199373112531194322840518398156,42837340469862738669863241236418771,43486615319706200879726026239840470,364228593154586083668350306862663209179,366887049146155915414157920983223898332,45110475893359959425771834543509725,45434994447018386152554990564085982,41944676733798531495709248820711647,41944914447302065171209562179834080,139867361505,42269433000960491897992718200410339,359576294931625373398847799130706415844,362234750923195205144655413251267104997,140940447974,42593713841115384949275560861864167,142013206760,42918232394773811676058716882440425,42918707850803954107855503203832042,143085048043,143084982508,143086948589,143087014126,144158789872,144159576305,147384996083,147386044660,148457951478,148458737911,367551662906334868636270641492388483320,149531693305,150606221563,372868574889474532127885869733509861629,42837994143311386508185462827782398,8762595218031459531729811590746367,43567685481380364176538565123379456,44542112777886345611356556604084481,45515668438861625791706024665813251,164840174510815104376209949159571198212,44461220852975272587126889360789765,44461240662433752828473741698601222,34401264526974030852492955592593672,26936753373896771997326899487871241,2537310171669615372174733669216435202232586,30830976061325863755319075576123659,2931508511770125558515583160588,3644646608061341711345616720141,3169281252668908119266956415246,3169281252668872081673844429071,4437010451524426632295009489170,30830500677841897104213320446415123,5070913132041662716939237069076,3763492480381300689683561189653,3644650234838872628229737812246,2674044787859293618926168248599,4516285764802221305012859179288,4516285765982939033117443494169,4516285765982939033116906623258,3941811461496542637806823084315,3466384448673483194015612342556,2931509719957967308410813944094,3684254645279851767947855532319,5051104882929962842485103202592,3565412399737351657696087249185,4516285765982812925730270482722,4516285765982939033117445460259,4516266421989107470946063880484,3288099321908733349558586052902,4555904683533645479585176228136,215350837716757361802056450171237142825,4199315081582879438439014732074,4199373111202938668743985860907,3090043418600422826861503713580,3169281252668908119269104423214,3644650234838908665829293297967,3644650234838908665829292249392,4595523601084369933857034866993,4555904683533591429792578015538,2931567749577900431328611143988,2931567749578026538715785072949,2931567749578026538715784155446,2931567748397308810611199840567,3248461060364195340917863092536,3248480404357900795702069694777,4496476307207441694694159094074,24014927634359034497631122274652475,24015492156778941549673108507726140,26936159182022499016046890506031421,29856974723800339592255804840251710,29856974723799454148540266781774143,36348603640773775629365205426770240,34400789156790314666822143133880641,36348603640773628055414814773612866,4437085405367964597072870510915,4199373111055364716153771659588,24015492193046716318264766279848262,28559851261624356414445016544874823,742377803594874048087289179309195068366068466422583625,4549711394572603867728902718383357571207631179,354244615838900883189965544579389296973,2341300877963929563555027906908830953804110,265862394982955378107340423002442961231,34401264525766285750615235419705681,244588336937369961579110928389862035794,372202987712335879953086845153663127891,36347989618887365047954577283879253,24442967122921556187740320218692124384543117654,2945649008648099477916497586525247643586905,354247131342993247830427383323773178203,307072357441409075894304606987517104477,2983765290098246530558186921721035900064097,37321812696675042628810070742700387,3479275619725248328983523385117586881175982437,244591987919657472651178308204752179558,281811670430531522800075408498838901095,25962752094399687247816819930993000,2989205151613979592774820041780085252690281,2880193821469335973430541766318724724396394,25962752094399687139712835882324331,1287211731689061390534399006215223190654449637381280109,90623227136424119990711527259184409138547530666352,34401264526975211570229864594411889,24443005254488965829003691903844314729217266034,8141604095638547892120304075643675190909192072249525735800,3211666673355196804509224523548354820213674362,5620408538847735341439116704470729969573630332,2068999877609126981555367684919829447741821,297767761025218769217853953518480036222,3644650234838314113696827478400,200727544564406592507241439458740343171,28559851265248772599960081387229573,26286993318060046824709804441833862,204715715834672574343773432228915319175,265862475865002155865607695309296112008,4516285765982921018718397141386,3288099320875715681430851162507,43486476661956663344217073532375436,32453885830526723783090145503744398,3010983222528764597526372168730215557370257,285803329859305104825625751834766807442,233962301564951795799709984695933473171,233962301564951795799655930503409701268,34401264526974473646414915732410773,25962752021863400093087530986475929,265862476172013705378482625205320028571,751327671079381300143742187551609514912241527158018460,29856974723799896564089489206972830,34401264547527393225536329593557407,180786690887019922300633359198328099233,36997412994933269703086823031706018,24014927634359181999515117696553380,36348613619248819020188510105637285,3666789717468756055520180534594975302442822852179804280407148453794218,37484250253795169763518807280128428,2931567749430452586125570871726,24487568606009404811366074138861659119714832815,36997412993724048735567014504174001,45191318289781158529746954191278515,19179936804909312769443233098106911814829117877,4516285765835455165716335202743,1742442458414731581779862038066639269794237,2308640420286943201800505777341806254494142,1742442458415276285070030045950112242635203,30830530399283615051696364278157765,41964343434077515671559410883274785456876090745899158254309677809013166535,6081594889664219728005653874627445730352340126189458559433,2989205151045824535865896785475299803140555,233962301535226727747097546739365712332,446096283949101959950209487,353583896776798888393265819896591225297,11683460271360928952060639893885396,52093929536524157817306,28559851377683448706722867151114715,265862476172049973448723401007897776604,289791500535351403848500148974770360798,2814898825899734948486219871193763530478047,29856974723800044570495402229895648,289791500574969112473386983034631885282,289791500535351403996074101564446773732,180791640716103037802978328794078908902,36348603640774365979214356245156328,269408099157023010857464874322448136472502234062623210,281815158995070158871328370235706610156,36347989618887069809970807240135150,3054539366062799777760968558027702160593392,29856945013239396436858044321010161,29856964834787577434037588602556914,3644650234838908665820970750452,51227305405238391158112936490643762428241263719485884791001590,34401264547528721391100839246729720,34401264537855839094671104567022074,29856945013238510993142506262532603,29856974738307892383735678217130492,36348613544293647100473243922862590,281815159054502161532197105640876184063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 71051731293204824332596155943295897853112323979939725725438354446613346207723615039056264668565382366086851293637556874468295012518312954012825633996028747828887159063035439434961287590283287533569711251595174100134370848764930860245371409347516214848934270592848791653656559343220698159809666325335301047885806699388075143700427958426132224425513975908846599701107933317445015068180731715533455692724915452860289578387762787414434613508773396200487867136165224073812667985523301335614632530538417457350264167810638451037624730673678589361832957503574223738837622620783909432363980904574567766721179239153053088481598719529348454213847995221163909095955622404796799269860147565008488650881678226196485596050121688524746176190724624770634365485171857840528825557725603815841369879313484697511940950872761562660326460688764688682727063271110001071513543116292869972071138502545037877057991050415908554093438520116656062842924655650488400988845095011352893521672211932248911974085703441026838051184117546974832096723770825123454668673639763665371157266528119290338114192520965903851427517886679741644779070728926263217273883617812125266255510290773290784983791128454412195078882677695904791354568321862404819915563944605588208195292753160615438974658927323624830970432384506475084796153806055370951637337933775819596840894244402346650880952657639108886060022441816147814052038690241888809003846468468998290046457143894294044128199370613531755917530904856045802691697444316060969774750653676759704763355545038964659787190003230830756464188512221392880128622505084434659779039312888178209428943841194347070063133115805518324832596168511427548042323172374942860065783650654190155505687623106457252513559431880542013110160866746119365002402214342005681301692330793616084876256283689757489913345775666612073540560951663291275626821696735956892265799147168759374439325710194939202145056451484671307598210644865779426302710766047218466606962047086685291335194492584417474173083168392922915664650107521892957403195023821915460905989778542988930471651023428025927116170199234330009416459504268305001930673367675730030591076399935081687407700293410249693290912009678107878278882453436637733365040411382211475649381668327164247791018853518185744834939617899794342966097811008882768756483610452087820447547714950480174434583396620747535986033950288290050214126250338663391923510341697229425040140177865110873249722291776319369814487294126177254405956676285961652225049894600158190885428652492551460480236931485714660200742290685822993300351318452131766150369483938721531497789972784184282261118706663425819148643097845853377188923116951196649879794351135916562405146752038953085871978191685439493324910453971520460262972183919117844395165428255175270173660338195788839556073057052776867276723787268518014497624629635444296124421727418481305404999784308760749203287375855256146522162467455145009258352777130832946523453223422784707636369686627902671118355231482959718148914645162631266290365247987554669231715583728871085705943978631066461044126879718401118459311818253406557506017319948274126176062907101521681085020736230018789982736271669055418957154894753519249485303638536625647925403978613713883477200818255020892510333246260901057443481285703318146961670143149027730497177698024489381634256545434820720751374597443081627921135554508935127309466016821585354624490488613391446063692136612458144983576486010036611624326109695767948554881407254277721783325622939086528571487799846598991874833231782038081661127393156066446932227518821875506346662781947142090606036168768197658035393494302305944273979083739257396249490069724048640093068003965917719193022232190603849800623063918316934040791289089544430768050118266412332139643914458286511638463092641680379236151951357094521812110760787126002851901544734016586910815579533891692051471482401141334255714428261698588197831856540023111710222020283895182832242192157755112087037385291035198929471904787302830144055246183753210294754922646039064957805153921727220374714951399507731612073810617647104015017699744556930908418752600372065468554121818384116754407016153305955428110282491941851693264750803884997624195220508574)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24016086405474498940258565040116228,3005538706605378617565642488995519949181455,24014927625896258540359344638300689,29856974738307892383735677411693074,252563705030939839788697532302248219155,157130338433510667773913501818234581623533955617303,180789044280397931634582743388680098334,24014897915335315691232747059417634,24014917721167018437698118224187939,3054539365494644720850864710102199299740199,36997412994933269685059215350305320,2983760635122438561951862257168802094256684,281815159004973679185611412434631168559,6253333179349854316893615299687232091712189258716359168560,354245183993957793293813470082250150453,29856826160113374148393130110915126,233962301564917944991317048532981879352,4268717090459947002090647458365,25962752021862366931282220647486017,281815159004974888111431000675795243591,36347989616469513300632327317918282,29857420400348812579478538015904331,28559851261621995177147189905330765,26286993318060046896767398479761998,271179793743935201530920368754333061714,34401264523347696187571032771793491,3169243775968373949579543351896,4199373110760162767775937892954,34401264523347696187571036262011484,2896650335486922270927977336381814061732445,3644646608061341673967591002718,1595459957349382108992000183049648198050710214917853791,265862394982954168886372903193915429472,3169277630613869768457377845859,265862394705648344612942549387177366119,34401264525766285696563237355786856,265862475835275876673440246468148990570,354244615838900884223001227105633669740,3248491284690277327364642050670,180786691055414826935007816193742738031,26936109651121710621469832621757043,2177924133907869592566920800272141586535028,22068687892318255800852101250421367,265862476172035466043487901105787507322,54455112777958980424315,1426203646406363384273394831998,21905774902143333542426947486847615,3288105366537777359709937373826,3644650234838854561045811729028,3644646608061449760358647894661,3644649027684030448490648081031,3169281252668745956693143196297,2931508511770089520916028691082,3644646608061449813135206027915,32453915507237153225034192329904780,5427397541800995218319548551821,5229169955971864506967905407630,22068687852418981315028874801877652,24502874092334789106400322591855253,2931508511032147689380639904410,37484250253795169691344663130608284,29856964820279730161315023095763613,20122091615089734420924066059522718,2439425823114748954056358815575385381966495,265862476172011286936547585587996529313,742382188679714322266315170242608121380887699901911714,993848156205877428237179536917616913653569662451258019,447606166683197760683615782468577704922341420401486074406953390756,513830074090679345509831334,26773830569670458164952863059579559,8762981469831269181649889574097576,1350391315466406106555914144838116137767594,3169281252668782003083959243436,271180036964489387983281088936362644150,299844449949818659747009211,299845040137656976605057724,244591987919657472651088220817162932926,299839136170623927715238591,299844449949941805049320128,299846221053572051559125697,299846220945362515199922882,299844449841732268690117315,4595523601084369933855957095112,299839136098548741491266249,299843269178027568961819340,17841946532858134903299077194150035616030003917,17841946532858134903299078374903785920026645198,2177971988874254330416229506431207556518608,303084105487164304880992825030958518993,2177971989361051972779168423480728937304786,12132955743422263375749298955080807433797636819,372203961267996855232996961040084636372,2515532099862107225952533110326596622226134,34401264526974473574346326309704411,180786691213895330036846605238414873309,1481004571746467187767210688394810408145630,4437085405367838472092169278182,29856974723800044570458016686969575,2482864992150849978330651996594366772024041,19179936792281565749173969120292328886955840235,43243523518530599723453031593022190,2482864992150859881850965973385194234057456,20122487823611007087001757280506615,20122487815148526457785744114455288,446097317110909466358944516,1350385999690495436123919754833508273918727,2373971310124390039708249346692825772102408,90623227109188237140005264530433421037806959727379,44715231907040337171220,2989205151613979592776000633400802663994134,299838397850439439918338839,2297891166231496493352251134744,45600675622578395648796,36347989616469513300632329734066977,1341088528805853139772584984166979449330350821752607522,2482864992150830171290023718777727933092646,6039735675043121258177237581257567863383022990802980810218112026940202,1643332911003745800454481823917686101250975134443246379,3114405128404368115794575498863620751041787512733856764718,13757044944276752311330548941594231845712715805066093007663,312389269266093624316066273632409293625,271179956003210821818590253090073219907,4437085405367838472087873819468,25022786482133265437489658901949736665025876813,34401264525765105032823350836499278,24621373084511261664838530014612047745557205839,20121952922279871530287079330157395,115709612884,542844293761430445702779737,426754503997075399563645786,15577920661409089415911617509561190,22392701331374426247702810854560622,25111423198109535113332885581654124277511383157483258131878773,51686558720471920217079460218816928149183713308989914588080996327523521404,3644777173820909651959187280765,26773880087272767449926807406613374,2248356640289046589891889730431,446118420186129790085993344,3169277632975053034082530235265,2009142084206316353665429595411869469873027,29856974723800044570442618154554244,29856974723800044444341828588966789,1219691643706588112381437673259745670075270,19983776301745980031751617972803803339795370888,13462183218270795326402105868536406906637550893653872219020,134472423808343525672186717381100619281996276274062,2060145019191591904061881324431,234622372461494951896500310352523793296,2009142086154061569830041111404025210835857,4549891071638355204385111628441567045143860114,13462183218270795206606759948284646480371709649520095400851,14604483842678171126063670352778135,6081636801147521014431497846807428893473238013582022972325,1269188493229822430449706386803884937553155005617705895,426761587546799704031466409,285804709508811731431063030512051753899,1388506263144673708537363877336868237775794,8762912169371864912962428359250869,8032388858218151860399957738623927,1287202962679106736687261877935975113250463131167527865,26936278010966315509361283783070650,18823977806930198898093036393468860,220660366912704817580584099726724830142,4745496987223230417133649021266538436152844566852170083282773814121408,22392612131991309025996220290667457,4516285765835347066117178299330,164843339052058314873963402088046531524,2482864992150830172498949250124597560742853,233962301564917944991317063940373484487,19180949504510483034374710783696058599255479240,289788985546274739647263435732494717898,25962752021862662169265993107379150,22068687872975442687037827812201425,2482864992150830172498950060809913882776531,28396621403532583885443751618253780,25962722369331634527283676212892629,233962301535226727747097546726480319446,546329209269126762632302446688593689638892361587204096438724301786,903462354953117029419936606319093223529666120871116517806690538464,3169243775968500065764688532450,45434875596309772331040014178816995,5122598870948824552263256196400397639399438817967044063767555192722406,2177945404801116462586411520497713007825896,30830530399282434243902862874022890,278644593320595867425281739901218278747926050733860478624069801983688388482028,24442967124253867258340214006551148848245773294,3763492480381030438511077397489,2983765289854610086548302198324994844136434,34401264523347696187571032771695603,233962301535207383605547890398465102836,44945903644966468406768773568964820125790593192949,273216176219428579887158182430895334496711638258636005041971976090892082713592,2983765290098246623645770198004447636624377,222825095110764796374057945084948923371068308131109491833055866505867706495698964882920447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 343695272165776516337811399708011389678025819190150348308481425782411817638610106235305815540457324578192301760986497796035040284450225284919217896125155184746587413649474657743919629470762071732637630837243729339129753030208622671991796031689983772135629812782384220295383735802037873172349503480941095627574203855172695799197712377439329901431868941029694223171635217201440357254878878706746990399229680434717229403481232539982633050702885206848158273424002959274921934764692021936385136900581774011663723789187860727464741271086222194706320161690408501334018292559939581837368376939401158543365623575292293126592387286169978758450774368963048833087867562524413610392806756695522598341303918486845732492294734387554209147959867134347202666159234909673350884661200371249336815396709215017450158709930497954196044911815034043141989728740221969316971050876523761253083414018653926964265159518107581344374209767187325286417995167374336896417433625932443105684092889625612730032637818926583710283680472914539813850255920635825922487298912805131417909821277990640328059067359181694336905284903179983082024283443060981149492335188143575478680282100970566642393371364196847872421260059889892466292726321141906902136489604226281710080882667954372689762000017332379390049002314266438945144945576993783946769676117787062887142503144536929758944239844821491477472730361300454897493379385719459368222535627411385650014450769004039502339162987712740682018884504866184750329291797172200498903168065957007684050122249229144066224111270666973937574378407113805429086188664105558799893204703450087204961193612171846316276009096168968334447437196089501144897980378438323527963847066165293728823252668167450133430912674006142713555637372868643550386240566053395790099804988108005091888923022026293796463917649491550072667897062468342603512504275962954832503681663284135947239604496075642317955651938346714714404905965569048514061644851979799770379140610292622316743563376470704745354657061320965364431781850297319802758117280814152416241411497323284312928634256936451420101984781291008380668915482020232206492661960115820323610566290623348452709613139787080927453606504378819189018214182955659742315964957342102079551002778875862426669991939937785637867879895475922585402680961205609255649603682460419088977734402082720985690183314745732936383767704147486132603981619881673571783447623329237669042787355143713789184708581471866302996578239156307890311243861916685999677513814875997011410074133762687578077111707618094699080115512707593606070047168070182095073298104948017399686362325343632952844672897394943067793453405767637264556483396407988695475617813009666668812287453591282932821932958137632722465115886347063961372276956089035961081253337717726839088350343667205480998331233104611032324261369453392870486159298918682410617088796644332328349567556505237733948912901017202524861473694622855972688375720060670764875859828911410909361554939833523902016988885942292194066168306229410004102772635043690930399192868219728513483471358009968670466865928431587189474687364663509214261534149092395580503111821377893701888959133340309694195225538682075953060602358187600162036061064797552289866955304126667459889603109618861730352552779365525220382568153040735160833643977863611342282733637795268615192417070832380875202954674234667925130839246435459440623482998180832002207402227823607610711431322999726857668301022717322675614605954036985716466219266234339522661873185422474777865842061550200940853105437882857051117375554370932126822770198727422861752315386570312589975037058583610900659760178894452978522448265164815139832840095302393235811012000820298190136610180585926959269730165269645233420364901167405704331978371059827851561634200362929633248200785365744308904804312636842786957987002868601198336791533251970594134830271109614265395088939873412840653960241899024869340035763705876574603888873759820200604073870041112755269318497515981543456884861029740824772133595217850632049263962586232858117839404017005591746553656569519373726920902247719961535171189095376548275520487050237682297882529)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [312389269206671292323956785090665321495,252563705030939839641123597313348867098,3268310416200443119517873312809,30181414054132545665014438540481583,20121338816967101212437026122765362,164838308093323469460162515434941453363,20121338815758913370687130891981877,164834008153161644180411881376137221175,20121338874996573697714740879692858,164834007578689764482531314728081560635,164834007558883932779784849356916790332,20121338815758913334649531337511997,164834007588594493722633975954495673406,20121338815758175392817995948725311,29856945013238511299404872841335885,8141586158628819130934744450660123121291832237798641996880,29856945013238510939116907483534428,980516218044207988565208044641,20121338885879562549517003138438243,299834856075577285537207415,1069691426925276478632840238201,3763492480380742175149576852610,3644649025912854795834472436868,16459300292661694534590970801746099266046235782,3644649027684030514460808746119,364228593105076946791299697111697069192,169495393450277552311563808026006033562,28559851265248772581945684221498523,34888101789465955160890588653884575,28559851261624356414445013590611105,289791419692917496797961727574533379234,2341300879505531342716954443364465496200356,3644646608061215557779493000369,669741501215052879916647627000404743656626,90623361093355105214142986664599817210710806238387,233962301564951795799655930492403619002,517877265604951382474284452403954741010684215814100155,1350355419900505882371013825587203908277437,36666525518529784023732779418750536509025208078391648421168934559823271105,13756422362115573958333445822873317465617052067719590352069,36997412994932236667391087615382726,28559851261624356414425221307569351,28559851261624356414445013590381769,169496691524505485973770511015980307658,169496691524504277047968910785315083467,20690514102113076430638282849391820,164839931379433707182463191081471972557,170161873974571344807955805815078393038,169496691524510322119734754520197764303,18912420445254101317983566420004615504652571856,164839931359626665668399319360317691089,20690514102112043214761189948789970,20690514102112043214796378347410643,154930235777607768131541324864079086618438071129300,28559851261621994870869425868543192,233962301564917945138746848550918657242,164834007588602956498591247724615734491,1350355419900505882372341991160510995993820,34401264526974473646414918148330718,2003747412385888832357304233166397695759583,154930548287521598646156558673881656612926791259368,164842040977842471355792895304453756145,29856974723799454148540271345177845,12849496287153758696543951874064697933920152136337104114937,5070913131451222756199491343611,20121338855657450383119158996112636,20121418122503377031615869644444925,164834413870671107187067562244206236926,343625558249287846504772475467389277439,356253224209244547297358642540052550912,353594768217674715551551028419491861761,351600926223997341742195317829071344898,348942470232427509996387703708510655747,356917838207040278180076016448131142916,351600926223900614688460788207009764613,348942470232330782942653174086449075462,354259382215470446434268402327570453767,343625558249191119451037945845327697160,6155244440322429373402386942466098060387708625938859496713,20121418122503376905493087966467341,1101571788808516321004462835463645209207938977741903118,20121418122503376941539478782514447,164834657259547663609853428612878603536,2902092859109520153825777694139589201073425,20121338866535568826065414220322066,20121388411947156639022142146254099,20121338885881776465105605775070484,20121388411949517822287767298643221,49818193777157103712754336288210083385195977345422709859095830,90618454248770252260401437384040698099946676655383,90618721955723930136061477183697468131024361821464,742346376670484783226195343018656293399992246785381657,20121338866535568952181599365502234,278652103283388844088541734131504081715240453072518238454196999280484031763739,408110241638911085516699856389919494601303455574001416190445065501,2902092859109203241176753672471741269644574,41965961030877544709983008768419078134733822398210395670052933480223151391,1595442421738214617604447044440139366744786795952706848,27388475216903625739681943236739754508885400389953081553535397091143161122,2896650345465887623519623051674575126467875,7185233900853688642842804196932568366705455847495634568125475247461668,2814980573583903379247919549492405837305125,1350355419900436557730142009869515766404391,164834008153154391953659784501436355880,20121388411949517822285568275387689,3298172095968716063496147670315,742346377741181934812892169086877583467065023876142380,16459300276710390281536875115043824055307310381,134473851578719253198229512413651670271303238030638,134834588155407523866028178196363660232639872341296,1219691643706588112380994861314590930638129,408109839830804315846846118090131584720362817546264870047252059446,2482864992150859881850966279629968895251767,875484760133300411986063691510089566008526696514625896358058464573,164834008153154391953659784501435864382,16414698790966601071415381516613434306825557315,2816396539895942304773429517205112240353536701729046273015831685240263893243204937,10691431284768925579922860321267045691437206661459520001355,20121576578830618953356532565415244,164841148155622269889920930542384584013,20122210471842386576274672207795535,20121576578830618953316950146815312,164838308331027303357844204636950762833,20121576578830618953356533102417234,164834007826278979346533206725058893139,164835955333800986484763091520905811284,164835955333776807378074988580585084245,164841148155633152878934897594391336278,20121576578830176681887321360962903,164841067303300562545683546817104975192,20121576578830618899333133614880089,49818610600966383295448174029435167360006727508103265800787291,20121576578835489416238141333050717,164841148492357680595768166015000122718,164841067025994738272253201805386192223,164841148492381859702798553523996333408,164835955333800986484763091522784859489,164835955333820332249301890201746150755,164840580277879647277984323418695669092,20122141143574737625923878314841445,707616780563811394855375139284315464814832593187163697867743565158,10544311710653547826187224169777822879708907320075439478119,20121576578833128232996708926920041,13462183209135250334532975961627251905229877329966246925674,164841067303300562545323258846915335531,85173797982515573844015502284506799912445766984276073849034092,164835955333780430465896714775568684397,742387303980117248227574243612446633825794880055022958,20121576578835489776526109643543919,164840580277879646245074741682017670512,164839931092195341289925763284823446897,164841148432936558710430211785148077426,90619524826111207888272892256123574774700194534771,164841148185332829947038016667753289077,164841148155633151845682998282214184310,90618454118077896609680974859329675234516358239607,2816396549173506991659976285905104139891460244947208048368675621204818009880892804,164834657259586351007184722599227200901,1350378685934375299573801178593915577046410,299836184763583539072079244,11062111615776978281362162199286295348396660110,164841148175445026258994099949547296143,2727359651995927866605236276473444334115037992133419585288191313808026815139255697,20121883652044204362916965118383506,299844448832870965303448979,3288119874385482498208415913364,9318315261517382109458348164196750447585098297856806360470,28559851261624356414425208422176153,20121388411949517822300961438176668,73925231496088204403396550283463177007281735990479998089958813,3005538706605378621194190889318077165213086,164835955333800986927791194061106582945,10421721050504090664470811563136926772785807022084993750437,299839431318533505114641830,742387303980117259526823543793342751608675394067633577,164838308578663679022314945219769406890,20121388411949517822300961437947308,216847988566988223277625789070244350617423957414185038299680697643368457726861186620200370,13069864338248276181569796225225203906982056129612545627575,220007354641290670324718418861317232056,4199373112531194322840519382459,164835955333780430466130939344419296702,1287147425616806494608958169611177744363659612090963392,11061823038384764862144888175847923717189473730,299838545874804772916434371,60667992735722935263488654100404942153324110070843504620737991,299836184691563338093827528,2608864549458867794452528113717970670263720413508560917232453082097413127294522837,28559851247114885305740639739614680,164835955333820332249806337343966549465,164834007994659380561033667237796681178,299844448832870965303317980,164838470877554586983692931239275664862,12283359694998944284065693935077356376885380179483909396153399750252807475649098872507954792338915,742388765481694682118859761710431534064169444889073125,20122061915409861457672151472018918,20122141153246734352579079967217131,18824324462786328815595410224682477,164843095603713473847179677371082774002,3343431645838129127089133664905355594566566221652808628888157246199284,271179793743935201826572683689021150710,4475759256988571488363667231815002582191396127728018074397844491572729,216857701941106602214707371371773647186617854615472753352080304219432780495829273468999167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 45198392651918166129473975711536115614115100912472765377488774647553711884760612943974307341016547275004555428869588262672841966006423330885839969436807119906522705161419320242962077407037273809388184148568051523005695243560380579157872684465138120671300540929997435422278675024350393333139949153714015774177065728626169015778940639042705129221672481603369939812945908866888127265590726377780712835424279086193670063821419513124054387954638847717496641178859645157748988957663446164693819822653500103715974654436426136269194351029504532999221617984051965931045665743274025777407740349839223374746512281811402593228486451574958962233041907759878603632386665909425230652329303583651227918973037733573837850208350529096324803251883709304600609762159273370978449548011724970364546315800799942544521998167943937120091765656966164354496115118796044742064582407725582130269258923868621526179610024476129258932874774998580478370012891320087672348416586558360942772557751552813971932841559876656164827239137817625929470880091108217112441000434792294730385837079984023308735744337657840804477310966792814286010715431507587684244750387203467395924485438573832717564416855324041719076514629117441539141621365473990754769971627907014683937953849956144032484968316276072846284109766814030809264050891864150773923815706272202670048391053184780767159290782270484287253958111927881388197796477710026202876237146817315623609503322400414886298519124648505569528619279533750536701920711749938769388252549875678562763220363008512462341675804804271946933749657662872191318691417141747716313327097573603259530461555067821751669566309626129458895138399556466488582909969868736086760941229891484887787052228077522576140834961141197483778186130699917053031800326256304633376593799425405265311256922783183535721220789969576721132981179766031670295830263078440194819548236796519222455854608522344583699908799282404031225133394463322433090045897421438472390202409856272018865597480369297869674774674840498779654070775679067397168575697720097525519469768869608511092653388077188737566851553564803480236381011962643493992874098240417389678555582604609457749696789991770104296286115658616434513121776748563189403958632711722068200130241703056231564922998015412116733743940450091198519148163603749366118898320618961097130070504314598847075774777547753021460284012114999830620808217675694182618784852444018973159938332035451907684491659377846699576407278763993587364559866823893999984976904487157738288175941383014450284582859157871565292313542072037510139942697404210069934287148845274569153536454176147592858041890880321334236263379211326362220648497759956283484308932507465440175478622984526632967911891765234026694904871261056771152552436819779830106306088926611319072157697448834572272940862025184930682675285555550790685867642602752598968021760633839397292875808656141291058670335233893623920572930970101654180773208869146356066092245201584852541534526054757819066513153555103131359547185040053772737807672190568753084986405219664187853807539363491859765846139545460871985927041844521741592871579744971057957615921805471599940992152059593395508527103668994003157007016851160670100799141248314574874097182547858609262590321588084520228623908691831393049949844174032956053387066740021068822398730672934731073232929980432242403300393690364370157117444303032799313226057362584225630594660012961983791188464706264008239495662236920392383849654819205355046034511462817644909115764084079829343151605328699487503646016698692252488616973118346970099254385623156749026560272767202515427967972313176237497022287774329605924222864679234460539968883211495524598637797324838619685437194316590471882703638856968800066583377885116953627011354651150810040379633792996883739440943116935026587343852402633530237882501710513265606419754397821482888584921892470703431951129795461336390743969400125775995796908589385674394711948744730064620070012680484228379022589299535885391858892033362254061178891178605064266084601056680064051776474723344382522123552193476041773286173533171448552410559830984366962655784172023397805785411796919664546731722608410299600356)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4745358745958893655266460335580346952965319528210774322473222428431873,90623093032458582519891989013216715637043140597264,164835955333780430465896747761991259668,2248326416552882041053756659222,394444193033097073781536151266258619741031265307887877849462702533826244646423,299838546018919960992290330,164834413870671107187067562244205745695,134834588155375619878645065775128830731442913908268,23071653669853956570706413751882378265076857056339530810264185191416920353717966968497,22342582214580676453985646272506760124657140260971457205240834478056794439892726814408,1889953984792138411834344036292698269461611871852710844977257916217850584757278429,2373974635628555856524065313326667855730484,4199373111202884625542819256117,1350378685690946779919835122068649195640630,1350355421847775669111592065342565349824311,164834007994659380561033665038236555064,204721233283982611673207668586012350265,204721233283982611673207681780151883578,204721233283982611673207679581128628027,90619524826111207888272892256123574772500634408765,1305106358004019235829778119443328843361216951914862398,996811351444664429064090193665314714617253068323821375,34015149326585552256902067154724619344687295909893742619871733651702126400,3343319728625930876426018461516083314072924852289194525578051402700609,1499433556518425815925988029184247604600266135190906908710131805450782162554821624315670271811,164841148185348546868425047327556245316,20122051953856237478292948811290437,3773541071054302089057411372872,311059067694840692534686244283934709577,164834657259605693820172433881928865610,299845630649543360401119054,299844448382418643052664656,308312686359656369129723731,299835004063909425617246036,299837070135292070292035413,299839431570735084247390038,303084105328699515157919257274385438551,299846515913216068434728793,299843564361983535566231386,299847992157079152766490459,299847992121050355747526492,299847696432605457696429918,18198758464010641964600161548785616210478503775,303084105487164304879425301868961863521,303084105487165511296776045209302865763,742382188099851375010330351274268151581165321145751396,307071789533948634651359398930759948135,164841148155633149927131542635953002344,164841148353708394720066016332910958441,307071789533948626829813810888343557995,299845040065430045965162348,164838552007193001590374622630234298221,20121863840168905536037778648209262,299844448832870964766447471,2482864992150849913039064835883356398032753,2989205151045755200341150800331802130257778,1643332910691464583624929046423744192210193359734839155,2482864992150830125343758140827049306363765,13757044944276752311321905795159658372526028109429868861303,13462183218270795326402102704391358919670773280897012864888,18198758465339788830755125738466887655005886329,6081636801147521014412888330189403489805191613736195364730,1269188493229822423137897625647414033382532213930104699,51686558720471920217079460218816928141871093102880780113459540646147037052,299845630649543360401119101,2515536752971547323302065915727314904422271,2482864992150830172491865394120322248349568,2482864992150830172498506528231632348125057,164838470877530408467300638655781541765,2983765289854610061156432749788305144878982,742387303979992017005468753726498597986393417897744263,164838552007184539995081035764069832584,303084105487165503770486448737296324490,154930548287521597996921376113710971997436884981643,164842040977801355922724373532226525070,2482864992150859816558936397067786561787792,742387303979986572487598018705036930824504945754511250,26470701729368679599319551718393324992269787630668314458155623404410056273828105426835,164843339052058309855854494896496187284,18198758464010641984441052543004753596276021141,20121943073166090295449699878180758,164843095801792353682326921897555793815,164843094741981473644180252167097849753,26471887443982739528162520316338266659937725820370490183785802186775626900237370267546,164843095663143060575212798974473017244,169496691752285240143399211202246875038,3343431645838129127089133664867235328840302445198654207898386453239711,1388914707716803676157858502240321746254898888387860384,18198758466004483978093038910148556974027708321,1272182745422862607342840650053483459915723652084438946,1388516896157145474065331156808058372626340,1548330372021818589793844360926818363957934751374879910183828815096854416238019585986753828804,8511596061657258682333412964111833669898307164097139356098295862402626987435227231300322070730743,164839038309606153717478921711234357240,189002986863484320383599435430775997127315504558999975241611184698509206628519762588702713,17264460611674485859092221983660452199994606083498411433970648660105189793223369047633815394079057049502157438336460524934195439728695295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 12588401208143754497989066413811058471593623057748602774290344253109453946240295220211053107128959392192088827350327418693430401409995137989033832404228788557536984663883370376448066268846931070282356448808695628529150889867168130769094937916640666579951063593943142496823713976599947238487499955290577992002257831995895180790639737830474690594225711232905584927014416551204257827515769986208703871426582999874128624924944667955012720770827514750815076897177436975440835762212309215914419026074290204601109230438590068451751389464294051839108700861160159920851723940435024087397954967318574651949281368018489076258198753246742625794453073418498682643056218892329200366694306893198917816453593485628560433072228228153650734226424272165026826183242176116343228331357253663297476949903660662205438116147487131341475234007066472816103059051680794441181675696184402144718554707847798391212060534045506087557130398857857552841019294996183683565833074819219546070208290144654219557395357029547537876807215605164681089950178892246523682467557274983544697288019359255366249721122905888794934030754468131486772278931467040335777709065774725926239554764236537230647585602835875568850051556331245596916971577257111837486722638326097919586020166544556238971542850323905439241210786803333552980944086500005290197565656037781734358485656749407785619745287770383406806758633551893664578356685230645014282373792980381252167143434110238943621651836486052376573893898837453626962649628080391901665633842535719346236368800645159861482289340952406240091090872979379884393752830637364337327734252623697475722958461759068298464718897030504148779953207227278439766048202969456260161725656027529740157935671890676045763326955115942323618097041837163141838294304242664730731949136325806848292133403903694031674400500779210341268126494006962558198726334767903138199804736093833967391349361682093093030378828725381970256201543361560869504007488139497818571404899136976809108673133233655876607215000958978057059875685195045814812029977758361919520561985416493021662408275493377510345807944412134891247534186399298549853341707467177950480362095862064201510458632294082391744151511058820417174690130325165137133646383855827144683509579679954868503561659129410300852385689668008890440134068161755805718485297770804815871397703087540477357418814739846317770298656793460308186605002553914568164114930492618601369266629818868842779663098312727841323992683876750130047726363270803272552786968772546848991424582513364848344161781249497253248301960080703553093431386542721727463007501992151836482508762949810809061694339504245094446229186112091657530733672031174950493182342260397688430507560316299374545793064772334328111539319904797349297914654799023878393079464040879398191082101999687702796974317424583627875569003896217304498311010771029213471547861431686292104482093316696493229136674851544142886407407834380648998323766936520654011342626540995286191848735400045916521174089772679817774370760379284287342189749594451633577756770349617162052728526732387451909193621054782019944622776152103960766731021371635992497684916644905313881051311223211644951488933411424804148501184653911598087976270188419193191830740990224143683407951266610495147729920062890207607687795391381971737277537324958910541729548)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [41967578826783826100540995615010017439223782033854929760434653253351872585,27389392036123533820756454294891215950497225035251441703058834123097643109,91720289592779120406633148055022792795383500183656,6081316494425093317629666727762542270363694215272490702961,110287305117126670011772282896266126269981132430540653486938227,2896648341239191278261377147997243233605749,7945199259091434008002494668827569869041534051448151709815,20122061925084220376478459645696121,164838957685111356472822260916527863933,2248321579669120118593408833729,20121814272995472432424809190037700,1388516895346007586145929024022753142282442,6081636788723017448413943637248297990829863389113572923604,15482503043417197991099622465387426086565100154380925237050181299440089440284500400342,3437806271526608079808603551591249525245152726139112590543492612888792,164834413870690454722710024160394385626,103904689875262808735426622696961270425574862537004390492673199923870117052962182192712299938054248675,15482480796862385121774930484776144838899561813451748434721261720919319448516551252376,8511596061657441118799337179559345316950311611454629996852625113087728576856730133669969444051455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3255844299058869324510349287043309403056306986725390933171238298988614245459438870157223748854757191670184365313703172627057581671656096135919023814839947291545965902581355143093725846172503885908127751061677507610299602820768199122762312958624756705213136598528085555551727206742763309735171740738084515845030400420068863408926710885256607189784258008309752483444098810825462616592899957689333350181455161028407551728937467582091633674619005881767600065935244296929604641727550577746027133433967235049041184135697063649805440317052344378336350490159927027482914886936355829814362004332405970745648379535911784422298709769071408691467344249321151744306215877150539565071511664311250923915899601842122797437239615159250774999407693672121611797705732786668892235757468802689542569195483138907071921457716528084947621259273189924778332672251922137533250830569741981562179564925442866286225887150553562226230231846981293899901113479827343107856048917254766594751411842565247047767942464392274520808905402026766446396465465874761246010960144006558807861298193060356574047579152013833723282441451419584544556585790099375837502199696482694197430059363017162659384247358022251990904868961850015397673472988309322916949548116080110800827823527653709254245405916767154516246183872982083373804305581975169729239277229867031762430623826153697034111618436815879519634485024144761373240425954831065696848118447367980916710236536766941808793115274420621754366920366537320315574668304976964864870685938913979327349043099744329238751946909596676605244917914311811578268708431436103685085166749082341326192761141329889747059912429079993198713457504314103692381941346171861062916219788127471993763416739311538124312937448266418540150123839726768563125972745265885852447130665717969845538546893836908365069236151882576919665349995446672981565433938141973269334521992209260666385918249046520272380857693546200106109636554962309245936919934581574555455938162707012968601528470055225074598054544821441513222029279383076993705316913966877739149635538109615704048022961314747080076075102055782318338693926816975067365039894212259570707437012186336587584233621476882546233162369715654014721343339642369253383419939397945970177082654403663376242535370267610501017426291403856160198694337027938620633878796437546668439741182040816643043924553601126544115948309840593389405599411769916028916503309098387104215326496186054770746492234711849434202422410067543844610970498888516866572050003304404134667545290563610391082218818920131797686122595997229456297079193238544609952944546825016455948616091096362341720698432510186454620487523188106160674130975025461483798017565752421856715433701015727331527831130012206866925036888645029949174065770579774778445928182490745415895752296848553985390041811822520779290360700407377014899710069049437416620526156113259509054577535551726159529257206839328997688395364800347241052657520)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [23071083049165324855580444487565579714648132104821384607961880119094338330538650212866,164843095613558968083718778975315827204,126832664931676404458274501257529039933537119797686189366171138183589705299806824985369288,11374730440574188761368398744586260346729142990,31403265592313988169248318136574811362054156270650644343353360356115894676205049318362511674201908773622891779735402305395441,2308640420286943206636946925556674265619352,3343240745412325058490372132299015173627449116003795552362043338464162,1350394637238232216482365780378740558568412,1263255766746556271518283804611856987233246,15482503043417529841083148422612616736486519052051060754786200048228476752398072781791,7185233900853688642846458040294211962124792149279566047590365050018784,70711527271586684811899717432542614941709169643857199543917538,230706942034697310950242896831291301046503177550501189877215425712228493990904,1272181648850538048726552436924163006242382862850890745,1350397298128459598229610866314084134296570,189005172988554198296512178812147332830856078392029486963719475761124027628642927261096959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 990359563634101304167666150057493133193619089630745916322236762103636867186306788707778820108573117249924309650473030120554939324265302155456337641070065609243651085774683088808130721419051023490596648344741173916129839805114269424137320953127349090757237836041139939299988816910266719435261789494245734833824986176208597638132262409206545603848165811973974133135589087764718188112166950890537043832210873496146613414265168937132020673924538577275266514063971661563362975327345845306029551324656334632728191260490290171662963513029716168907906352302547768508838244572287632395869177315871470036192407532398805099147084901932581113336500779748436270345191342028232478656399900147876111183495500419957793936683947083455452312368315253253345018377000977392903928936738709053405651836998349228999710537673548442155737946529260092849827555159459734205877189825874450635687886405206399813542040317362126988845528987113092153242222989254099669168661348889461666866192417886094163462104440472025117786434394414355853441709449676379949173873663272704439577790386955044966651324650812424024758730571585656949151039473442278741680248376886119406296201357278396986851122413016652803340740150007541221193102759429152447052380614108391091361126392215426668647377992427163198771338521694758915094518303937833231166383885968391681216986663046921085112207112413133848531576164053815280311464358328293678365536082179830281968402492617673604176355902692374065856569896022291184790582121239381500555625056973746113745290626004767254144537526183826267879791560457012314476426860074419777372408334974952573686493340716445741112383366038041153950327403934990382859935423035801139958175459054988280793232965175808797986574424627035342478557834442828486467770826302079378696099939844602067276241344341630681520277699356731754919829874243838180520694756275413782283781067514487487016867961613331874277686474605740736465990526698300638715287086229323044184780859193894729212189022695756834604554336437492865849156106585461724653758797081352384285402736392634462450354420283433613219766529608135650352862147190506662542821216787150383658978270429634621356316260007827607353687019300633392804866379584528856313585274636575801070751061531410768306220187811653861341045584380185881509953788017989045120702228676973604727091773326809888929790460804163734653417328240309628213260007164427514377957306122630006399194338303086984115559824683569955352477258762937450532278364569249876424293882662223403114868691807233198964370345445602787460005271553587790955982215237532417080988175057485859985021585085595824372892907136083306965536694189494737817539514305754608377913368344964365546935211507099673517079479355547653646970330457602719014188234831040021637509905542449782356971260821211194689642397623732579538635165347507466169071846787925494)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [23071920530829369909237272412174648288665696953236617223922492409267522578139983223808,69726994937097757645137457648065761257918928543746861259133713247451476256022953688980908561739652182,15482503043417529841083148422612616736486519052051060754786200050884807899012248214890,1269188492159190642324450244589474625193217950967405932,1548330378337026616215377266941011945410048317260948010425172854218983007605092191824043416941,20122457998189123371367842158517615,8367254154674305579186906203006228374031208801922467531223259914693227428760506794594944254150372381423672808,126832664931676404458153151878042556305297564074402289703208550807176939985998279776247273,1292693916582717452977339241139221821723196314476693628080197868291538718240200378887002000703027738792042053373157014100650932851013038477778431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13751725845205888054424603499886463611407758755061434186444109860666092845706927911222233706518323297368552249344648006692235130474656416693375559519475919040369287262735508091070849196640374388282073416183444434438000978867769627043118792131013353042835820115391694384938238070072912051412951474881529476169817171056696083375414206472919432728103557497656636919677236900525207988992254919288545659697692670274007240914575277908702251517347041250767723009792290000364239317988518875539760454975361154193672772285485393386658619914838986372752084344278993553373086967970868327135660148492457161371188534316835485643422911449318920262080214052870355317408438811546992240166784109916364661877115122254068193688715823505864798595102000405426726490883078672469687210483220685621364205327736378045946430761634443215190633814680105914471934728340234445532860972977371086061744884200281588677341845696584856282972195346368327255627909000119233269211950671461137521906752085228899847706292198359470994549761038219387365411391890729005220839140204485496347383624113553285202333942785309789570172782643775421331037512274251988573441077242541846742514621848309564432604636042814599805508282871399169238995103917350726574759764545962140804099295023960818632647021512523286446642072088128082304244158110417044073960976603637821041795709540657968039202094117690536789074395774543391643448674962809255787739733167021788465745959860221436374376810178313395741271473697065768413759002425713282960025645779567025596432771363171694815014568160098072433572185638632406294309492928802175001850643373238409021409794000429693268222080523175412676317213805519557911493775602475248330604454551871349392218209901558818234607134890825940333992754611872922844709896126660710709973333186909497153493687923468894655806421617186260571239022286833114656942812352572439302906368307014691989790170764932054843888827096364450756568105723198614617237955896733641764669421093644784839721008498417196193527462663805525742971373745399620137088078419117952016757708308705296182658822965318868948071221362801434232435736191572132556202514270742562999541092365996852131788660733586405276746098945201647155176723321195308513835942553139813022688006365060236372064443540666982831248294945353121876869293092805014347194344131590632957634151964036180396789838041187310532294916633477470319253850320336001009227697173178958064815512787949848787687939390025238428105023407541249934596311990995406475774398080432814678969900827489217856032965338448453525261914320784652772177694346980086349332151151321192480472567774334700675264443863225102318072039530147138266917116847373628300598571535304901197247548555249485562106185780489961340383396454385886308541802167476935748730730390872207947179177337974811373300226783964755061886204793996674060619241982463413445934987090159469880)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1889953984792178935679095266432204191465639532721076752293237310394581658634395583]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 448 s7 7680 (Replay.Compact.unpack 448 7680 3153869330577529999933251194626483912841463866860953154273566276370564801735026304067163818132777473381944784806809628574659223623120934731056933728045785582062806095800861426984772331435493647915244574984494166257713935025325810481189780520326618698192098114195248924456947763572202713181072252846375317051145656069223063120264854075554872623459945370610004205905601386383577389813158850796013733314817389026104290331367118175258140225106919949780150147325090225893110587804510400660483661677679470507993189509799331808914689044463225013129095899099272679604930940198206834887445251613024276608310050121816918972954328605998613694076139040061079921791971988909350707906123421441739186204501734509075916743086852582828280188340610880669748567104974303780716243732853580924663075310912498417907189785416905006163420083426612032098077200428147664014373012887837968386435224346092464071294758077243190591198365146702118063551363807787792751473796860831079637195590540572170487496220219520113342382557972945657445026651109424335646070770017584071118456168182973694610424372991513129280872895977888717536678293760868772594704895314432958151491157248182946079819959819863571639392730318716959355543665171457871217527285039103411454611878678649955706860978575602579556408066237712864461475807580215338291549105726996766696002089740529320910750156269126394719211325635531529234885933884264506465789283538996916621108222210799709745199802311803365559865831835134962961300283481564115264901362951750136001212760064739328616958090885143507934371479319830456754956116233695430737149339377480967873479191251341658630603868410862276259220918659590985078237854273845962057693991496209517470148721701801764792889645243428312651516880807020047939092493866083920602048384945273859059144134996101306286270448929212725420867264538596346331703293745691768373941136853786268998964325717767651165933726956378629216340926794758619013367954869602652661950501000387286485935188918829282321612778662010342308599019683840638981400554001286451438666532678907703814857147682755806554546159000888179945853132770284500048713046550854760529385047845065486902662116266746487098291856285494926774505838037767506342396315422129967727414786933652738517421219487188384283859290967685692874856731379508482747073512501388348177581780753726617776286898681461518304449422358252781490103779212393904830048867348250096983897549237020730824004099676553151046137050278939388)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180070737276895519903282365177208200010173217492959240 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))) 8127
  rw [show get s8 8127 = 61966860498547015211501180070737276895519903282365177208200010173217492959240 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180070737276895519903282365177208200010173217492959240)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180070737276895519903282365177208200010173217492959240 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180070737276895519903282365177208200010173217492959240 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b39,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b39 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b112 b113 b124 b125 b127
