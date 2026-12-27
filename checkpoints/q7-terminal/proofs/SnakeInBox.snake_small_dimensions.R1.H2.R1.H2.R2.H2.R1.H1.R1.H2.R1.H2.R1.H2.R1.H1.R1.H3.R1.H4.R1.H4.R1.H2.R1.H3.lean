import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 4342023) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 31338833059849)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 48934106112023) (leaf 65426780774423))))) (.fork (.fork (.fork (leaf 4325655) (leaf 18143619768329)) (.fork (leaf 48929945346057) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233365) (leaf 48932092846101)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33537319477275) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 713101823203226734181224775704) (leaf 4325665))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 31339772715047) (leaf 57727112241189))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95111849812005)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 742796666782183246296282071052) (leaf 4358445))) (.fork (.fork (leaf 25841409253391) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878470707)) (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 30239992635415)))) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 66524279021593))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 34638576148527) (leaf 69823216705583)) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (leaf 46734143692805))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4243781)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (.fork (leaf 4260167) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 4227401)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 51132727140421) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (leaf 61028197556239)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 48934106603603) (leaf 4391251)) (.fork (leaf 51132995624981) (leaf 51133264076821))) (.fork (.fork (leaf 64327403610181) (leaf 117105840857173)) (.fork (leaf 64327135043605) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 4342103) (leaf 48934106603593)))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (leaf 851768033450251791294591041560))) (.fork (.fork (leaf 851768033450251791294591041608) (leaf 4276569)) (.fork (leaf 4342105) (.fork (leaf 51133398212635) (leaf 67626072629275)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718491165) (leaf 69825364451407)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 55531981545509)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084202601) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555347)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 63228563054643)) (.fork (leaf 64329148440629) (leaf 68727329300565))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076)))) (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4243829)) (.fork (leaf 4325749) (leaf 69826975260727))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 70927023825015)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 74225961426947)) (.fork (leaf 76424984682499) (leaf 80823031193603))) (.fork (.fork (leaf 89619124215811) (leaf 76425118900227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 960700713901814876047806603268) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 109411004637315) (.fork (leaf 110510650499207) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417943569)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4522397) (leaf 105014032031887)) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 99517413499013) (leaf 1054795642494563965795006758954)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 105015105675311) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 97318390276241) (leaf 106114751766673)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 141303955857593))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4555199) (leaf 106115691389089))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 114912455614661) (leaf 110514274869385))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4489675) (leaf 4587979)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 123710025113807) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4473299) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4473301)) (.fork (leaf 135804653068499) (leaf 135804116164695))) (.fork (.fork (leaf 135804653068487) (leaf 135804653068375)) (.fork (leaf 136905775325399) (.fork (leaf 123709622509781) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245066907)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 139103322218715) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 139103322218653) (leaf 141304224555229)))) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 123710025212065) (leaf 123709890896033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 134705544192197))) (.fork (.fork (leaf 135805324288227) (leaf 135805190037703)) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 139104127639725) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 4530727) (leaf 135806129692899)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 4522487))))) (.fork (.fork (.fork (leaf 4588023) (leaf 136905775554745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4588025) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))))) (.fork (.fork (.fork (leaf 98418035154991) (leaf 99517546799151)) (.fork (leaf 117109733105711) (leaf 138000454344751))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (leaf 13825064971)))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 98965710602256)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 138548666662936)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 16912449571))))) (.fork (.fork (.fork (leaf 16912769148) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 138550545711156)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 138550679928886)))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13825065027)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14362001475)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 138551887888456) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2482187) (leaf 2531339)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2727947))) (.fork (.fork (leaf 3022859) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (leaf 3940363))) (.fork (.fork (leaf 3940491) (leaf 4137099)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20335165456)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (leaf 22348431376))) (.fork (.fork (leaf 22885302288) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 29327753232) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 31072583696)) (.fork (leaf 31475236880) (leaf 32280543248))) (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2138259) (.fork (leaf 2236563) (leaf 2302099)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 38 1 (by decide))⟩,⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 1 0 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2547859))) (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 2810003) (leaf 3022995)))) (.fork (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3285139) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩,⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (leaf 20335231000))) (.fork (.fork (leaf 20737884184) (leaf 20872101912)) (.fork (leaf 21543190552) (.fork (leaf 22348496920) (leaf 22482714648))))) (.fork (.fork (.fork (leaf 23019585560) (leaf 24764416024)) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (.fork (leaf 33891221528) (leaf 34159656984)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 42 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2302115))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2531491) (leaf 2547747)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3285027) (leaf 3285155)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743779) (leaf 3743907))) (.fork (.fork (leaf 3940515) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 20872331316))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (leaf 23019814964))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 30133354548) (leaf 30670225460)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 22885613622)))) (.fork (.fork (.fork (leaf 24764661814) (leaf 25704185910)) (.fork (leaf 26912145462) (leaf 30133370934))) (.fork (.fork (leaf 30670241846) (leaf 32280854582)) (.fork (leaf 33891467318) (.fork (leaf 18322292800) (leaf 18859163712)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 62 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19127599168) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 20872429632))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2236483)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 13 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2809923) (leaf 3022915))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 18322358344) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 20872495176) (leaf 21543583816))))) (.fork (.fork (.fork (leaf 24764809288) (leaf 25704333384)) (.fork (leaf 26912292936) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 31475695688)) (.fork (leaf 32281002056) (.fork (leaf 33891614792) (leaf 34160050248)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 26 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 41 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 21543632974))) (.fork (.fork (leaf 24764858446) (leaf 26912342094)) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (.fork (leaf 32281051214) (leaf 33891663950)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 22348988500)) (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 32281100372) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22349316220) (leaf 22483533948))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 32281428092)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 4342023) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 31338833059849)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 48934106112023) (leaf 65426780774423))))) (.fork (.fork (.fork (leaf 4325655) (leaf 18143619768329)) (.fork (leaf 48929945346057) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233365) (leaf 48932092846101)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) (.fork (.fork (.fork (.fork (leaf 33537319477275) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 713101823203226734181224775704) (leaf 4325665))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 31339772715047) (leaf 57727112241189))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95111849812005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 742796666782183246296282071052) (leaf 4358445))) (.fork (.fork (leaf 25841409253391) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878470707)) (.fork (leaf 757673105447744465411428859922) (leaf 31339772813363))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 30239992635415)))) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))))) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 66524279021593))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 34638576148527) (leaf 69823216705583)) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (leaf 46734143692805))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4243781)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (.fork (leaf 4260167) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 51132727140421) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (leaf 61028197556239)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 48934106603603) (leaf 4391251)) (.fork (leaf 51132995624981) (leaf 51133264076821))) (.fork (.fork (leaf 64327403610181) (leaf 117105840857173)) (.fork (leaf 64327135043605) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 4342103) (leaf 48934106603593)))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (leaf 851768033450251791294591041560))) (.fork (.fork (leaf 851768033450251791294591041608) (leaf 4276569)) (.fork (leaf 4342105) (.fork (leaf 51133398212635) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718491165) (leaf 69825364451407)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 70926084202601) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64329148555315) (leaf 63228563054643)) (.fork (leaf 64329148440629) (leaf 68727329300565))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076)))) (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4243829)) (.fork (leaf 4325749) (leaf 69826975260727))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))))) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (leaf 137997098901611))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))))) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 70927023825015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 74225961426947)) (.fork (leaf 76424984682499) (leaf 80823031193603))) (.fork (.fork (leaf 89619124215811) (leaf 76425118900227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 960700713901814876047806603268) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 109411004637315) (.fork (leaf 110510650499207) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912455172233) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417943569)))))) (.fork (.fork (.fork (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4522397) (leaf 105014032031887)) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 99517413499013) (leaf 1054795642494563965795006758954)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 105015105675311) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 97318390276241) (leaf 106114751766673))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 141303955857593))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4555199) (leaf 106115691389089))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 114912455614661) (leaf 110514274869385))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4489675) (leaf 4587979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 123710025113807) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4473299) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))))) (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4473301)) (.fork (leaf 135804653068499) (leaf 135804116164695))) (.fork (.fork (leaf 135804653068487) (leaf 135804653068375)) (.fork (leaf 136905775325399) (.fork (leaf 123709622509781) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245066907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 139103322218715) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 139103322218653) (leaf 141304224555229)))) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 123710025212065) (leaf 123709890896033)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 134705544192197))) (.fork (.fork (leaf 135805324288227) (leaf 135805190037703)) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 139104127639725) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 4530727) (leaf 135806129692899)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 4522487))))) (.fork (.fork (.fork (leaf 4588023) (leaf 136905775554745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4588025) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 4432411) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))))) (.fork (.fork (.fork (leaf 98418035154991) (leaf 99517546799151)) (.fork (leaf 117109733105711) (leaf 138000454344751))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (leaf 13825064971)))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 98965710602256)))))) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 138548666662936)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 16912449571))))) (.fork (.fork (.fork (leaf 16912769148) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 138550545711156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 138550679928886)))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14362001475)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 138551887888456) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2482187) (leaf 2531339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2727947))) (.fork (.fork (leaf 3022859) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (leaf 3940363))) (.fork (.fork (leaf 3940491) (leaf 4137099)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20335165456)))))) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (leaf 22348431376))) (.fork (.fork (leaf 22885302288) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 29327753232) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 31072583696)) (.fork (leaf 31475236880) (leaf 32280543248))) (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2138259) (.fork (leaf 2236563) (leaf 2302099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433171) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2547859))) (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 2810003) (leaf 3022995)))) (.fork (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3285139) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107)))))) (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (leaf 20335231000))) (.fork (.fork (leaf 20737884184) (leaf 20872101912)) (.fork (leaf 21543190552) (.fork (leaf 22348496920) (leaf 22482714648))))) (.fork (.fork (.fork (leaf 23019585560) (leaf 24764416024)) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (.fork (leaf 33891221528) (leaf 34159656984))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2302115))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2531491) (leaf 2547747)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3285027) (leaf 3285155)))))) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3743779) (leaf 3743907))) (.fork (.fork (leaf 3940515) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 20872331316))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (leaf 23019814964))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 30133354548) (leaf 30670225460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 22885613622)))) (.fork (.fork (.fork (leaf 24764661814) (leaf 25704185910)) (.fork (leaf 26912145462) (leaf 30133370934))) (.fork (.fork (leaf 30670241846) (leaf 32280854582)) (.fork (leaf 33891467318) (.fork (leaf 18322292800) (leaf 18859163712)))))) (.fork (.fork (.fork (.fork (leaf 19127599168) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 20872429632))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2236483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2809923) (leaf 3022915))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 18322358344) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 20872495176) (leaf 21543583816))))) (.fork (.fork (.fork (leaf 24764809288) (leaf 25704333384)) (.fork (leaf 26912292936) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 31475695688)) (.fork (leaf 32281002056) (.fork (leaf 33891614792) (leaf 34160050248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 21543632974))) (.fork (.fork (leaf 24764858446) (leaf 26912342094)) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (.fork (leaf 32281051214) (leaf 33891663950)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 22348988500)) (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252)))))) (.fork (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 32281100372) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22349316220) (leaf 22483533948))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 32281428092))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,3644650234838872628229737811970,31583474091724636917767,186104251986542214890497126556064026636,36348583872420101510567642270797843,337644439144631823594504201035474407448,2228525417158924850279311904794,26611551472501694385986224773140508,29856964834787578064664681736736797,43974660955555465882030788471492639,4476666847251496850742612987936,204715715923834479875035254791665913891,180786690887054981592196098807461842980,2795589178279578608743152335584827031729545696354209435694,43567507215594198805125342282715184,18256080217365912373479318407614513,42512821916204311943080085215842354,180786690887057399296261342489443831860,206045106109574001498458168018311352373,32886730854116157514563312765433374896712696565817,25151990491887668129870123727786043,334986226631124635566015799560618381372,149555107611017002656281555317992886343,2177945403340812686520137377560824216293448,1644360053834124851059899494347431228936265,22717804196366732980586534314741837,22068687851214777970012097658523729,204715716399240931661029344854877540435,180781498580256658232740009300354928725,43567269502090665129625028923592791,1481004571746774251303190768474697601945689,186104251986542214742670987781759832155,1366739490099697801733747252476442647859300,154208703819096938957393646511968260210,196739373710084838569004015051107209331,4753999269073820604872522731636,22717804196366732980586532435136635,3169205089899514502266808701052,334986226631124635566015735788138664061,204715715240452891677689824394535899262,110339657856,337644439194149424428049649083057311875,3644650234838908665822849798276,337644682622678749505226878858565652614,24989711405599679413259709092335752,147387617417,42269670743487100654289191162679435,149531234444,146314006669,139865002126,3347527697054309484932488564879,146311647376,204710523527910518759121982963243946129,334985983202574757716887362800646361234,139864215699,3644632100508856551023087980694,15578396065443909484708332898619544,101030090274871637800221066389944144025,3288099320137791868688260272282,3288099321908733349556975440027,3268289863133344097525284802716,232140323415797669238149278,47375869029320258097311,212692057929625910616795628322530791585,6154882267793533346930356730734165266135311712500276596900,2206991148294064896001969964121238533673771585601999573157,3169281252668872079474821173419,26611640623527778859129845882032300,20202993461656632660168403024515253,196739374274607258476056057037340283062,206045106109543777467506054760994902199,25962752021863400093065534578921658,24015492156778941549673108508283068,24015492156778941693797094019338467,50021464261089407223584607547418061751979763313588908693164265,1644360053834124851057981014944967000494314,196739374185455023761037313553412002028,24016036828635119678110564402598126,112546911607397776044286712184767738778019303297306,745377900545703515152019601195010220063130535532466471,416362674466421454345885381514823606855196307673192719967908565292,209004190203027195483829063202642501465242642108880671530757198129,30831758462400725410223732161384754,265862476172014914599720371987679809844,8118413251565346254632222408207788076391731520,26936109646286007343011323707789633,1807715528376092308027882575648795357778243,38483127579145354973162360207560558175969754042353527807729953751755583859889371653593926180806064988326652383687,43162096766047774152942870219264456,2896553964591018391556215411051490582794697,24989711368122979023220606944547275,127329866580817281538457690639899174713746156205257954303810147661017162968900093587362261,27499590739130243844827522408549533431803428599367745110770155523977548287]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 924540520376671034247326397696713977688991058934822891266573742294392047557471235619835819906478453874639430170377411005324826525242544890160736554960682935775392182999421055183901656167726591479984634904188881776810541229121709766361297907705538809648037530584869027523346009145022711311391513919788192783667882374850192776553245280308012067005995677707605312106035106357961954204260817939642275841244344822736880696239574155163741278114863342451017042333443014691619414632817528559678061385227125999204992389819466872876475313176130473834190417770180750344238011532623138954269049725873399221389063407633206740980544060229874217358277330538599223880535999186669589028336957007749995228835607507538856299425618252455785360819219550104263841977719318118356216933314540366499489549041887034313394069025590423247417659141037405306117688164654389027126926017160499150883940500362227470579872905660375007277114084161380852106826038545341668394252208488514689326259347254880149883731248332983834417818026926860782072605891810615233622801363805340833419780954184644958326814704079130608390042205443126847791406462581545181385755733730875302542365232327743238985521529766405627159134332860479805083298659231267947812321907726129248920901150272803566270694318484159433962560698833040588791563756355433581305002053481483336989851355482902100400148507348024891229112608735659637649001908003989646147345231273823935350209610179695439153801009627065547030688271438290738389573431845879401077960368991313422402804845456441057890632401674918342615012312931317417275509160266339893951392184314550073659230452616502388100893377374718071443085128150673681233317777059617789298651560495842765712754383072902018164495730700509582664915318750620566229077313114941086585204962317388826259343191273546066672102154803647223698718051468500970407640746858616028825357115509667564296776147475018819036351075596954000859959342636777425305297254431864143573022778560409898386629168185547148991043967817533499620446110339706466855901716770307108618145663511784616409338488915206534518591696566674387662485599656117334596352633506428378340594453142770994959659892359827921391943576470254766122292555688561976036686656683965241896075282060777565767304742500385553260188130729141048689119568462848859490960037088729037369747448368430793113485827906387949887552526139460560256670372951932511175570272077007277699375849356140449609480881004778003332540149708196750869394135439935869438239974120117441438571045325897470828370970083334856663489329302111798025319623762220609578415918442675149786104139854565734934602805839823163127656069674196053271598371653782254303065072357863468686731362134850840420381264142023603985527582836310419512288693710472787874941439808864033439096084939905830206526736229662386561975817360824271195390126942607064752747792417862139896872149143642601449598313138976088661292336060768036178699522341165847802594110489157839595814096908622910893899834506645510516709386191158612899242809266178611037094896773807482677988698979136285215907838135393699441418497979403248231555170886881559226912696898440896713520984369208287293073352715539240170131362010313130053282078896817126)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290067,206045106198743160141951853787515392532,220668398865760987745790957904384791152,43242750948432238402841872903017141,180786690857339584946068513693184037664,29856964834787578064664690595205986,29858083935000943687662457752916865,70047594940078510556942944797519015076749330966599193161557128148082434191274845958824686357624600736989676934020,265862476172014914599720371986606068614,4575694797429831507103958143882,22717804197572706780649241734026123,29856974723800044570451421764785037,2562385147830960970405542898851382341553668614868902750466874861521692319653786014377528292994448651995631174481707373455,180786691213871151963536491380830638992,4536095224758220198756466627473,22068687848796335998934887491474323,41657524977320113908159717963498964063937754141591,827662427258572401453511522205702636180377,42594189297145527381072347183256475,24015016763624158979734246875468702,212692057483966287548203083734434747296,1644360048722908113336188652890461175059361,29856974740725743986883371311043490,212692057454238801643915383324452230052,127618220558274641696612097738641511335,8564433617335821123647478101532020073524827053,32453915510862602248068972507796398,10220398796649574549398609526375697841906753553275437008914629022872876225616676914987650156869824537017029551,44542568424457712653901311507502001,196739374274643526250824648695112405940,113278777098418822272698911679437475072252835992504,200727545010123037155373195676716569529,206045106198739534249954757431967028155,41945152189828673927506035142103996,101031713531268881230498279541862831040,200727545010068633427437175704557556674,10073614885226209972655516989076364277695773393968667016995423337152113161547013887271168969470776493077533636,3941850149484205748954369037253,2674044785497858175912212894662,904031575804392245143645056591249485087655456158094280,24502874109260193320881697697502154,1644360053834124834132871930343378427253707,26936109663212001835288658740384718,220046931581730594809975761,380176407275923842260080016913644009504578146004177874,20991059131031232049386339198451298256372771390041805161141313171240693715772475246166177078935415675235263695237511045551062,180786690887057403723516010550748517335,10000222929514527684295906721000850097832847086144539769890738174551534689367951145652505066035860625873277913,42350324925871564904188193846432730,42674843479529991630971349867008987,42837340469862738669863241236419551,42999599746691952033254819246707680,42675318935560134062768136188400609,43486615319706200879726026239841250,10238746785577495121491496093538114537433126073188783257904529733587971608625384793452210305294705542509466596,10091962874154130544748403556238780973222145913882013265985324047867208544555721765735729117895657498569970661,10055266896298289400574566422488100184411964645884578516860440306696820838394074781046185511310503642350588902,10128658852009971688946112691137766966517454725537963512820043149557202370428906294904426105010027664320336871,10238746785577495121503432094112267139675689845018041006759447413847774668481153565691786995559313697274958824,10165354829865812833131885825462600357570199765364656010799844570987393136446322051833546401859789675305210857,44623618776673100561448618115273706,44623698062872319335597100512646123,45434994447018386152554990564086764,138791064557,138791326702,138792375279,138789753840,138791982065,138792113138,41944676733798531495709248820712435,41944914447302065171209562179834868,139867362293,139863430134,139863954423,139865527288,139865789433,139867100154,42269195287456958222492404841288699,145238496252,145236661245,9926830973802845395912424451777030713484793234661897025076217651431350097477350859554687782071728449138037758,9926830973802845395924360452351183315727357006491154773931135331691153157333119631794264472336336603903529983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 36071295346989974083824894669613460149476530218905228787296380743652824534516234780261464816329916917268077835849941242516581036813702661933240475837809166753829438029283188757783878132133623097601802825483712190604861927527708825763298218625709175307725304291428882689295333150460548255497273572700775085018540688379137450689748109408126942275391337075040912072659472567965392425318103254938252238782993877663657790616039555355348019437618667780902334082838558308785118125893111089986905182217022954256475419944930882350582682914939869203554370470740379955450522187788176236757576012997258902907122521702924687978378780814435426431895322467347868864372010763728915590969640697357137036964402120811221608382098924239780777357755007438080094367327208170512028481247944730426248216423937675316639879322246828167209343230086838183448531973701221758710201911607260700902721962499702868707058649585272184478619898694973273425930561026500487626164887431951089838534180852497068153950271919145747117679970762062561539806081470124904291704545337138152550617727870293897989686844188673933563514367745848581382048309872897566831830503894694076061550459906533260497577122816214159580982533683886250434118532269915122749216943801325095104414655298691291629009724360597045787962500722235233480784908387483252386949533843618500387769992579309503705515086027198031595286661970086761632431547224442170888765423870460827215895523064175559732414139128157232470797145946477077107691821959080009484443454122304981586872122578726079614933963024909850582029044066860642597700484874797909378688535764987314808137176827760847884602517607887608061703305774223821098744634083325851733649602668178883362911671702031010034466495954822268723510440074333763411072516311496371759252686763468464805734266332958974672013687257146093277128661205119729234419283998164162772364410089457611431043308700518296380508895836996036827521731848980941991759068430253290037446510904231015576263279223768857535772850147174194192384984513019077062859365536347960137338415576318416691234660959377193429314993809441250509172952469907155557739053334265120156036145846179453929918875233863551472201770741758472663654060444845857480145568538719423769863758146203820764833732596348726773507439915217604752432317761077082319326383510681624390859548859034218175311435399889263496846749782947987912050805321515299196792984680540070984544484728112270721983063664456987802690088081779658503333328930761977736696707738471044801919281648509928118093431541289001896528088015399997670249700310078600767360470354452321119782019420669127382211854104643918454005344735399485076220813673126501201143427799026118217266135626071849842699311184633779747514242683663289181824418832980584704018296150431526046513752597995581943704579976639078533087174424475823743900331350688213224907791679022519348832367087669595696644693554487773326221252953156213460658591644989985949454128126973790500510281070508609721664869463943408472202290475609598691761355249582662909876461651989543675724369342656256325687082218769705623153518253754785840138749965110839176046291812171369121065019800024420839926995392495988519400050635086225073706271378417403522305507910)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44218049870799285927118155486925825,140937827331,140938351620,140939400197,140939924486,42593713841115384949275560861864967,142011307016,142014452745,42918232394773811676058716882441226,42918707850803954107855503203832843,143085310988,143087342605,143086883854,143085048847,143085179922,143085573139,143086752788,143087014934,143087408151,43242988661935772078342186262139928,144159970329,144158790682,144159577116,144160363549,147385390110,147386438687,147386045472,147385914401,147386373154,148457952291,148459787300,148459656229,10147006840937892261027063257726031059801263473622052012955026180012494693581845401129409563170300515047281702,44867086978116139380684467528078375,44867007691916920606535985130705960,149534315561,10220398796649574549410545526949850444149317325104694757769546703132679285472445687227226847134432691782521899,150607008812,150605435949,10293790752361256837770155795025364624012243632928822004874231865733257757651508428845890750569348558986777647,10293790752361256837782091795599517226254807404758079753729149545993060817507277201085467440833956713752269872,42269848960903835281478738002482225,42594367514562262008261894023058482,43243404621879115461828206064210995,43567923175537542188611362084787252,41945350216704183943947613135672373,43243424431337890851080237217977398,42837994143311386508185462827783223,42270086674409139736314939791774776,127618544730145851462618919374583895097,43162037289307330768059620097659962,43163225779453746131677400647472187,45191149885203199064922868645237820,45515668438861625791706024665814077,44785739406633699313910045381366846,44217990394058842542234905365320767,25963197756440607443559670334100544,3288099321908733349558587888705,70047594940078510556951096422929863748588886387434078970622297702725124962192405685420101673504086102570543715394,36672854840490146402280107889759299,2931508511770125558515583161412,2931578632419250345192301827141,220665883797424726302504623100560577606,2931520601028285667213412930631,37159692081219339868212979138925640,32291636424574613711617968346076233,3169281252668908119266956416074,3169281252668872081673844429899,2852329916837526664636671988812,4437086614293784211702045217869,4437086614293820249297304687694,3763492480381300689683561190479,3644650234838872628229737813072,4417277155518394959670354580561,4753961791930654664802058638418,4753999269073784576075503768659,4516285764802221305012859180116,4516285765982939033117443494997,4516285765982939033116906624086,3307908780684068547398021354583,3307908780684086572792720856152,2733473164185317259833700914265,4991683760158784831759117456474,4991683760158820860556136420443,2931567749578026538715247285340,2931509719957967308410813944925,3248480404358026903089242707038,3248480404358026903088705836127,3684254645279851767947855533152,5031297842006212819711761978466,4991683760158820886948710454371,4991683760158820886944415487076,4991683760158820886948711502949,4516285765982812925730270483558,4516285765982939033117445461095,4575694797429831507103957062760,4575714142308998702820923479145,4516266421989107470946063881322,3288099321908733349558586053740,3288099321908679299764377228397,3684259481425906158219733636206,4753999269073820613670764811375,4753999269073820613670763238512,4753999269073820613668615754866,4971874301383395579727426819187,4734189810298395324043813131380,3406956073380423191238185063541,3406956073380423191238183490678,4437086614293820240499064181879,4437086614293820249297305212024,4437086614293820249295157204089,3169281252668908119269104424058,3644650234838908665829293298811,3644650234838908665829292250236,3307908780684086572791647114365,2931567749577900431328611144831,2931567749578026538715785073792,2931567749578026538715784156289,2931567748397308810611199841410,3248461060364195340917863093380,3248480403177309174984658392197,3248480404357900795702069695622,4496476307207549781085215986823,4476666848432160529054062220424,41216362206317068411627154429088905,24014927634359034497631122274653322,3644649025913053013600563106955,24015492156778941549673108507726988,26936159182022499016046890506032269,29856974740725743986881171750917262,25962722369331634563314672255538319,41216391921713714539212265485669521,24015492193046716318264766279849107,40891843652658051479112226904380564,40891873368057206489992163032306837,40891873368057206489992155247580310,25962752096817538851015082238055575,2562385147830960943528605859185949494186129320073462544078050535485389702947728554023381503153069331254239990270469969048,220665883797433188783241912310643987609,354244615838900883189965544579389297819,2896650335649181557428597256690425469670556,29856964820279730287409215859889309,38944454997077481061004461380474014,38944771949623418457329287430149279,4516285765982939033100798301344,265862394982955378107340423002442962083,265862476172014914599450145013847561380,227315350527319094987707837512105596069,203386082170886125924148074849304646825,220665883797433188783241912306348758186,82372746414475586769506851614831613916771710602409163773651803535795709305085786851407803653088714347323450299571,25513157721147634890832986995585722050992880147189117816739001,91714892801540740355956259979051239932860737852605,37484250257423127868046414793086142,265863855375867962913309200399693518015,38944762012251852933385782236812480,212690516020836410021178806148493481154,212690516020761455292052988652118086851,1341079759840499971006083916684386130050996685400184004,10055266896845168929146400058731501233000168505113631685451253150222845799603632292061014642252819784603374789,82523053139773112096022519646607553035433260472141809924422882230041561529814360068877268929029510331200759239878,13470597561009150779875443102776468853170017479,110356576607101797108096338201424233487612941472969,84326733843343416015041640744941763872457784669703399585126081696178298061102379353457389759789012695129285301451,38944762046103104012139907586725068,101033011130056508903720690379796518094,37484091789007808107531414598554831,904041075565377921909525143115272847847696676619228368,25962752094399687139712835882325201,1341079759528382104999911124498852189135359725388960981,101033011466776199589308067765889012951,40891873363221060489695665292317912,30830530399283615249887734573470937,25962752021863695313050305719440602,372204367015233805325378681560091399388,38944762046106646003185838929745117,40891873368057206742228927343400164,212686865177187307444816908431369082086,26611551471292768566375994720818407,66696020751470984733766391730077383561898155393595328294098156,29856974723800044084053858399327470,371667483063232988365621621393456171952621159625818083517226192041315648654340804593637099190346826532237590513527832311951889647,40891873368057206742228918752417008,40891873368057206489985562741314801,3288206923538307164594506208498,119642852583565146901947117751872787727,1007356779870527214762848104592852554356002,26286993318060046824709804441834826,204715715834672574343773432228915320139,3424326298393483032964972357559489891447388396837733095775034699158864,41216362206317068501699146976499025,32453915510862602248068972507731283,1225138824171520544164167385034249424606612,24015403003335005581424214561461655,116933333969600480352114218839570596634801348810138,8478221264718378407111373875399961706213492848834927445023259284458886004113557324779682720224671,154188174323148101668610621911718310736983337323580528067789088705432326680413409265161715,6590762241183814053248453672620928400841694679032920848455809156993051379843712552319469921392014160070446165421937305824692254914194492251844074852920879846911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1037556402424366532807200767730109200343103348397205772032540982019465005358146500198282620867024494250322699770861262753477672232468956683973823565314018476508552389851459720183845472213152478364001265203590454758758428535735169562706355341322190445735779996538043199029535861744652699237770525695361776779947211772370297452927611121613223585758226424059030653368051707202809902371376940314141470035731708731659443319351204973172109515874219994751795514880736936270915607598763639770618206732875026899525760639382720446481911026242073099203148729260173412540623354544069345371123176248638810287842176540257300492277906692515359780996378318572010651347416196561257184888329622480974926793480711129705136901817987689430513942073584813337499630554920662609943990638828577786671241466724450487259101455119706027189725801270320952691370261825498782216987695125163323383590226981513220682475274331882473150155450538768695633984964331312988681126804180218714916080319434860579102886729108633075057282588842213493049260603982043276576138348107584278192022851190480750825445052425311615970950044331194940853702002472235505695073706387442006776312165314311257570969045404626203128280453717371759713260384323017598264731520650055277579923983058583254866130206040330103242868234371331925475429570513979852982697903691836284636028398425919602388013329460003091503590153114914647503932663424578488146476087421814322366037882450773053877874609715145954813630019890978043248232560839788265415628256277070525340693168574994925198908057056257933049344189148978516528722345049098737570007433695664331268182815890416723565869551090412954737308442814721557808777261966028912490852212939588846203651689222484575104971163514440704446965824329620932286902984052366859518381450552079867353730165252007813740507483883468674563378910313367073055105596854964991747112475669903035737498012170591772359291435098541617737065038406879002174312009627025994084545915579507340938245669587766595415189557690636323795478969162160019400147429611753135466228387339772048537269714215652534898021343330843555452341374756782349078773451885412987622840166565575085037193802141825227689589757156057840680402765813134696772776068369174892530512946372209022219342802476802171623735060500682304822752237080426483733507215039431490994136816558518648686205672042269031176330480103329698754489547491969323064534612937826929390202765634579136951703509978559437515816962442954615744281292890152068450919492417599571365100542584492464435025351224991964054746271548689095498090424560557377155617441915207370762945411993512190263616690928279069135243111090686138519285159774331906422694916941552364596967226551976479255096273839920825974342634106323261110445481554509819595526631957158171708259398696658786797037059172035437196857157573172589059876677235684861434089289195992846026079253040570139959130244987179889726107944439257039361880894036587782079926932338031923284468665291681830754461326013888742986833335548996684358579685742689240712185357661387890300481241182239597435772223113415517083914635782407245622175442111313315705388349275115894816894795786884995736326075040767179245054039557349299617200064819348052323054047836597522162157505377925500842057104375137715003937434396025482071041491665891872283776814198186702231969506361988522970159698111064521843732685052229577974381444503313498207973200706707929664202439350275794405722344313414509521490493649674318934683031278435736601027122450766943688430546142683767904915910698088573342787438591895550987872761206138085716353591493926485617889344222117336515455133205551580264805609718960636015344368158792308894177908307520807305389277872106952986656630731109276156732772060666)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [174443973988401363246565036099699655027577094983116954663274223265,4516285765982921018718397142742,40891873368057206489992157663499991,3288099320875715681430851163959,43486476661956663344217073532376888,126335341702675497637818128027991052803410370437319887334727801885808695029621357734369088,41216391921715633288841700593538882,24014927625896553688260121381279555,265862475855098635551324661907001448260,265862476172013705378482625205320030021,253903155390880393044860577660962051910,180786690887019922300633359198328100680,29856974740725743986881163159967563,36997412994933269703086823031707468,40891873368057206490011954241607503,269408099156990343750078204944663368059641247310124880,7171852665026073365665195712529478176565888393052274446602071262173011,38182514128550305521558563110673266799346473336562069743360280954124657792675930306258457102531104195681095620437,353595011675925481313622101479824365398,4991683760158820886940388955992,2931567749430452586125570873178,29856826164950110498593756398720860,36348613616830967308897256181634910,36348613616830967416983647238526816,676028851321021334290816729729626659786493803072739110639339933170936730023626384768943582737349813071278316619667297,37484250253796350409202527539337058,45191318289781158529746954191279972,41216391921713714629284258033080165,41216391921714895220887385137387367,2931567749430542671314674816872,2931530272730134617810258925419,3248480404210543035688134416236,24015403015424558925480083706877806,36348613611995263976402144514283376,22068687851214777970012093631698801,25962128096456232452716146101065586,200727545178486508242608070025156171637,41964343434077515671559410883274785456876090745899158254309677809013167991,30830520495764334128664042811561848,26611393006504373730557868005103481,204715715527663444600999124053932513146,38944762012252443247225932884711291,3248480404358008888690196354941,44867176101329992963947236874852223,397739251164516792961963906,446096283949101959950210949,1030085803425866628615685379976,11683460271360928952060639893886859,9927160217100231402313022280256072981183312820403713566172723295527574407111787114573845720336795465777518476,138253991962742876746046859520825104270,171958756401407854752253603245183240565738349077049980399983302979854746480888678515064467830826177100200300674683347674408785807,354245183993966258135752028319805183889,289791500574969112473386972039515608978,1742442458415038590909604812374814252603284,269408099157023010857464874322448136472502234062624664,337644682622696886934710375181049501593,29856826164950110480566163481204635,121319087369427989526499044688662689905019254314909,40891873363220765341772897511544734,40891873368057206489989958640244641,186104251986539796595883853344057595811,36348583901434321181318742463748005,25962752096817538851017280993007527,200727545634048443732645679314963470249,3644650234838908665820970751915,993845963730354090201080174089524756296421469681981356,206045106109543777319787973784808134576,5138005863615576079663061997040328267200432210558678615172288562740602600540277686252537791346424944804337587,24015403000916416018380011912566708,29856945013239101721331419108087733,22068687852419423748623281525495735,24014917728420868575359661779752888,1034939119228317676649006104805302704565537754622524517046090153048544829682550073971433379769,27098557110553816461373319265327035,25962752021863695313034909334673340,5138005863615576079663061997040328267200432210558678615172288928116011933266007237173745970453208655806437309,24016086405474498940258565040117695,1034939119228317676649006104805302704565537757545750848175166074264104603809238512344124987328,24015403015424706445376282910922689,5138005863615576079663061997040328267200432210558678615172288928116060933926843852306439329392813939154327490,24014927634359181999515119844038596,212690516020836410021160769758677702597,627197981398385751911994872685586946679740260077963698141148550795417594473491681189750858668075898738633,265862475865004573717246933364547753930,24014917718748576448615305640974283,3644650234838872628229469378509,196739779833647096794409754901029820367,353584951580955029456525739244800514001,24014927625896258540359344638302163,29856974723800339790473561267017684,353584951561122601090581810463697344470,25963197680277837977869680838186968,269408099157033899893044085076450046244453651451058138,29856974740725743986867969826723803,24989711416483701102559725712349149,25962742176372263093350481607530462,40891873368057206742228926537701343,13470597561009150779882697690729843553583011808,3169280052597579692217973643235,29856974740725743986942745207379940,24015403004542750683297541253535718,344805736732580243411761593382947792198909465959601727205305474275585371809437707228192469451804542327849859527317483,24014927634359919941346655232825325,354245183993957794326849152608494524399,180789044280397931634582743388680099825,24502874167286566609022247913330675,24014897915335315691232747059419125,24014917721167018437698118224189430,25962742176372263093370273354127351,212690516010915964745421141548668557305,206045106109574001941288112178397485050,25962752096817538760938691644266492,29856826167368552865974546345760765,1611636444846032052761212015524481206032383]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 47644280388650919574534095529266503969812160204461136126304627758656017222071262831892280039616686402468311787946976444741339053569779558220040600743859413937842023847653048241217909545821332743722330783446079820016640345427171620066756831013602003611829270851882097934446856533996695315061586556022535780430516408018056106687749687652092412778886321684840017416743586754427030523357378454134206916671231474985670409240473920620868702379132971456126659810260787027986937675034388630235822269212649002415779314080806540957060433870151344985145339826878893101097103563753881470786560583195860838403519351657568276346807785865376498629009512226889060990365011193172719136716039602926140300479543713986358031563615383131368353656702291391442426918316298211881061174919685311663073533020115968971783798471897194011174439525104563337058838221431232350564434238814259811506682350915343311031452768901210278149124609984507098661508092539839125929987585776658267630075498496308179064119905568099016839120042017642255399665552160526018163914529461903986524431363271291936970411678278334940825262784873155122268758502252878477667373970149929374871079711842916958341368151641757647580234066358450269029927230273853305681514782904836477177326534888534634718195293775171361937534591490864297652549324936214024333597192169298784912236917650922182613829589808430351325049284562074866650959286046256914914327982616644049122320996135619983983374386634235634344153790280652174747031673511514596399726340295044940400193296100608022244735197927308177625878860174998300671494285820825590586402014549037723316705844107699827866035593940269585481800077034469388242027334636642094765741651922574905782645819964150677191862489690860824287112578970587380274714345807431179101894633217227569476655880155114506035963850704338871882163921474712361129516331620172449180377019985192230597947441463265680049480948110541853978144589735164907200083555250254505512762634735927613977313873870278261590372882233513437930811209070155297959741513410550758385649099279631953393281036989725963967876187972812862792324994287914278525032403786902594525247456828684691611260244847841503987720816188839964285069076989846449962522140189736065075430185296422129474649414864904875601910702528297157780659096010186380219384550284859349148092153118330675498338187789633489914239742076398979983672488329485837856354484393298986647521356773890621541723566623792611494484464530357839171909021509156150410741256408262346019851460400928175618531074601402847175446045852849566362886470170246189799906428557582333567714968849063566382818291358820503100281169118694120363153156549541639729593479007708338532037635192187673163266818140416598332052354166614824361391678988031659735384125709400586853921743480036360294164151738776145051184563821299153804665519412300685869449234395816173662905018264611512084002239125223215363515353068332178297586453240873938991846211308868407438700985454625205524778231000610246922259218187967750547324408392975008124306852860006998805813822083624971542982342574710151498493507582889278039950556576957860977943969089656087957738532415778412956351949792589252802722568309092137481449108199477474301249599649457409077229782169850464269910678349993871885)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [29856826167368552865981135898318849,25962742176372263003291684005386242,42090544034738799244599803879754369164905940668896695215491387905971774777970012310468258296941943744652625680389,359053624936848659371366409,41468604950067456088078,2703702151933648721566110947343,24015403004542750683273349849847824,25962752021862366931282220647487506,196739779833645886687998519554443843605,5138005863615576079663061997040328267200432210558678615172288563097528863909614171524653310250462562087966742,2931567749135250637747737106456,4991680133381361948492717266971,206045106109574001498440136028421134364,163706025371166080703984609698564168187927975172127,341258444614206373135644478900970740532382366043314210,38944762046103104012124512275961891,8789255660271769926165393288281348193092260771863687336557291267355239410793231166991535269993714263372437540,206045106109543777467506034965490145317,36997412994932974555168432090945574,38944762012252443247195142530570280,36348613544294975410161736666748971,252563623901301424001135972225541380141,40891873363218994328232227413596206,24014927624687332720740317417150512,24015571418791378817263514471897137,110356576607101798486824804139141376371162039457844,312791155741084099551998692800183250173573345628731185101638578725917737477283611192006756256802802548100085330319415,904041075565377933208449875214025093337189220350171193,4753990806593047240681904969787,40891804034950016888066559675471932,116933333969600480352173641170382078465030152788029,36997413005813749779671864846850111,27748455833809861944499745350948929,5387822154583283352093532559426,29856945013239101721331419107989571,265862394982954168886372903193915430980,30994037522090575153807239197202502,265862475835275876673440246468148992072,24015403025097441221909818387503178,3169280052597579674625787074640,212690516010915964745421159140854601809,354244615838900884223001227105633671250,379785911415946031409221619287234764721608075282238735186411113105983960958157746453429335787743561801602679876222624733415446615,4753995645838190659735691204696,29856964820279730287382827581806682,29856964820279729728936473519364188,4753999269073820598275452967006,3248491284690277327364642052194,42269383506330724808859309045880931,45615444409196696627556248896414415425716113739550288981127854177836092606348462273367994934719701852647795169901320412960870,42269383506330724898931301593290890,680960565339806890616993811232157285972866629194727656177979717540922263701107673978430751252807324156712351969679511,83125069011206895827269752347311199530567371745824629234386518326534029182990524641046154683233873620047755319457,1238660052585704562474336458219513569653913237134560413323232195121464925222979102730616362504700070828277,36673023200336669877675822262917366,665273642082166178446273452871549173575141905085400698071827401105764909522592862547676789320064558012826,359057019408000589192337821,200727545178482882498184913062997465502,82973973315665688075846558647609684195779885334929693660552870024507954815515126612934510596675215135299625654754,82974762285909917380213402395499688938345060429774102445042909696854889056684158251993031849967534423731400186356,29856974740725743986883362989513205,36997581374121425610610668426500598,374375169784186973766679873338822321853056033391505137700204054355440072352071379015689670264384435082187459362582162332541098495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 89919640164911401561837383874642840651016808030303568636315689150116490061430876319247519464959083323095931733129217571769487382228956926129442079931306428522899106617037453769499276208118814555612198734083300023489659869537406426610894412382763108441060611192912991618180776980814352067420978894579791171841555447817985756798220311342332394767671171146931065257928867983505343078555051385994492064949191843832239278400717994092790294464907235986675491871610773630837036607996879763569761628641342120210996245670212536600341546658882903122096148449628376826860765803672007604895705189654353173477138840209015378523922296992072117387642043215634285612872123818947550747792712328958897804517731860609061358166718066301867002045447789505465102647875522485639549905535624190397174149989643101242700836379039512754822906875116872496215644819853335168617682996530427704909895578226089876690009389976534383209110748067047554102665550243613482174074580850556348835763471791275852235448124343721520006659137585835032224105245830260937288968414578872038358397875772407314711913302709228694576478646363223722360573549377248828688623715230146593892601375324440603472894844286690614048551502119085813050249853885276931477293797925463137088468593825432610508165707135108342558708983028528594288586248776678946343542968492093665701682880489218654761125219907812703510367007502968969235976730054216917159752034801342366267712514908732700372368751736826489192011934639013384558746592803896382160328259592796073768581716243275482827324629562419725754269854273400550954101595232687841512379613280818505771637917835779902908051179374849499641284030545323007493929236274511969881250186840214394839742485452848572913421341567361773588358632637180463737561391805290120477551580695564044764177145387978991495250005704321961578648950196309497811143100269443749814777791100273345241320814382165832171988159517996088165272963629153028086903946113144372450906862840409708897470522515450520921414606386123520344788418418691235902379017980410440761791014612131961493006542452014139017661697565340464212367454201819477712801790629909271655137812845476576658918507466812385151071192134897088848959165606773379196231243797840557499068907085452625832030295133101498822205658396235995472438749212708950725578706033448293382209010549429205076981003469542817379167590145125192968693607019008416385372398915001405540060107746546799793125299096911590019103425527555923617954225394738371284238833601360742783791370373565644333299097769521601057338556602403415004522401347733860633424117828620226175958639314782690258705734929153031287400419765980736312066180669322683376907626868545142666254303742007364098072353215867060094357345085615749309724530295883282374289757857272393561941216070733896682242811774430690601418989192890003672586050445457794668635653811063129606217710529762723989574593321390971623767168586505314482362678407669249635143524093438030683085689238710343299241827893119907362383257921663479938133627953874969015525867244453268268850526669849286325585043419670827087006639833809801972685561027890)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3049098175319061122623029178705868187835026,5578428951263698047934413268214590618709489555905773452264656062945619608831907287656637288962166976181600878408809683622,22068687892318255800852101250423463,81210161386983176079882215189143544485912214117393941353299072389595166073028231234330903998548253367,54455112777958980426425,27422946905149826026989546490665658,8550731804208802558221569387564680633372666795341074093093542200039688105736377597592138863842773327228803771,1426203646406363384273394834108,21905774882800077508576728058010301,36835133924361464179372770690439870,3169277632975053047279622986433,29856964820279730287409215054584514,24016086405474351366305971874011843,2931508511770089520916028693188,29856826167368552865974538828552901,5138005863615576079663061997040328267200432210558678615172288928116011933266007237173745970453213056537303752,5138005863615576079663061997040328267200432210558678615172288928116011933266007237173745970417179858787474121,5138005863615576079663061997040328267200432210558678615172288928116011933266007237167700603449343764531878602,5138005863615576079663061997040328267200432210558678615172284908049828972954306786480914612098368343805893323,5138005863615576079663061997040328267200432210558678615172288563097528863909614171524653310160370775646902988,25962752096817538851015081432750797,5268813058533514346204580944590,5199430377267353556949168986831,5159845313771883211573554453200,5229169955971864506967905409745,5467009204911340248280034843346,5556111869978225804651614345939,5278660957928441062175480715988,5120204632899912386988392815317,5159816296010221388152397011670,5318272621038750063339484912343,24015403015424558907461287150885593,22068687852418981315028874801879770,4991680133381109799695511460571,4991680133381109777699910097628,1666138785144305195157209197622216601213661,25962752021863695313028312264907486,29856974740725743986867969558223583,2931508511032147689380639906528,24015403025097441167866622859057889,265863855375866753692341680591165987555,15577801776853504394489991856003812,265862475855098635551324661907005348581,14274088619335996136739946431877354068587584232,163706025371154781616953599482190788302644208737001,110356576607101797108096330946540970069349691235050,163706025333054456176746963439358066351512062794475,8141604095638547941133592578218770630427721709496811461356,32886730854124797821054468377034102546341315058413,110356576607101798487359603907814437536325272083182,46359112196564013962451069071141614799954132090544990812731134472609917930016251142573134563059677023599624621609823605201647,41964343434077515671559410883274785456875522759202093493273469692433210098,48552154674371923909363,330041766593454182076881652,26773830569670458164952863059581686,29856964820279729801011659206335223,4753995642296199598409037421304,91714892801540740355956259979051239862490114398969,3114399134420688803989714058994491590768832532048722893562,875470296023690596394677211002133566475328172980013970532478327547,4753999269073820613670762748669,26611640600556564756721445286189965,81210161386983176079882215188260120953523021952602292602927613131681424124590421755270100897901943771,206045106198705684326987515821158079452,42269383506331905562609613042523101,43242939167307185580800907216591839,1034939119228317676649006104805302704565537754622524517046091613500885792585880292111432129504,2373971973440353332822661843203198518172642,24989711405600417246976269611572197,29856964820279729837049257687161831,36348613582981044467807019990555624,388070205934956382462778347,25962128096456084878763556424653804,26611551472500956498200064340237293,38944762012252443301253734980393966,43242770778445114142980012639427567,29856974740725743986936148138630128,25962752021863399894898354881600497,41216391921714895419078750063467506,37159692092101738279995128829877235,36672854840491326939714692990802932,36673023200336669751432079271697397,2177945402042579981707936028535229224819703,36997413005813306931700094663302136,1481004571746467187767210688394810408147961,13202983128245516506623520665225158532456881147,4516285767311230720409042426876,1595471651057511637145781069908116348316134054427728893,2814859607020515796908202152946818590284798,24015403004543193477223894873185279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 621810083005462172924744282890130211881160020530644108840116005029096805910733049643118930086423667726888077907830965726816697793233014783935852462981118640967049518755955660938564560109681521659006265720885759213492268863690866300961876248503999347663355464558187654093403845631074537342711858326187441646748643423555888348860426495535491031386841708627232969700757825404957884608175070395682969427856479018360170641509479712059308687122963124365126827468821923889284279154157397270888951959850730684990874840379672423008448197321782761845194558969770528505934727377197975351339566782786803328915808781340936645339712257970519392348161062422454292909032035468550458193751648594342937035137242102055425027257017201693531909252323436410183770221942901704888830161415892849783445315443216235717402152774577438287760629280774795640457833281588571240986506652115242743560361608648221293581897747781262714528917908175751809137077273965049480255249401876507815407259996798122131241762271514583866979735682216737394226950757779567606101657403284693252688315006118770117960533840443160635567988659175294310992467123426075718676158998158046413134807472473673315149497883315755569967315078235772858807827332593519878529259500817895068782805978453575774247240441873236238678155727670002451516205779294433176579404983173848744035459216889985955793346838302363412500117061284441992272728090054833609707791154651619297449141738185661532485734118543559304045031207484709586082568609055400644353590032935599545374950017795896164756806822721454834577600194857428421122727368913759633270846404867470167995421284085196891326459391985802950585269707494327688510134554947101013135165241588974776477449292232092339727669786781956690772650692831920118918388161323704437721946673920557288015431340348513907100416710738495039383967113045339830343676273502378533864142093467716204946373277966127835220698013881884685519999864210772428909582254065631345854212321152235512847966607977641566643405576070917726827668920820326003279471320701101470357875986787304191039553509468656257794511458417762885495729547588138879210269425072965469143879758977930955470788261902022308253578913927940620993721846956426794063248931165798261162451220243540604179639362984988396093065351887461813167074244127312030632118235480949478069165540462661729826404700512480490598551547502114985230215599264579363018176499132142098203357046782311881514907176155937374266214492657559666889159872536823943341087064567126300123747059365349293416355677889776198479751432802023854353960326406954148652785439244035702207225477360410293947552592998269657526322156845402743095041514869803437278069480344520077686461272916945062677582346790807928135925975086437983286662885432074599213331030879151392222357458325532732854275525705623865861614932831145853002129119941675264172416385058791436247207594869445960654808633210177085499089098274531115274743656458635935264109495276784075574535935806394299711362711608653000763230497952255368844994165145318046299176631530600809386171538464181287806026150465596302719183202252355623619504339548271410566690956299614007665245020931355983551014553893320175845008004854849527731384581265196304171969710394984)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24015403004543193477223899436588032,265862475865002155865607708504244788225,343610791872621557239770770623390915586,343610791872621556206735088097146543111,4516285765835365080527230213129,1595404420867097256681728889255074673556724579534216205,343611846874858987872655140025574595602,14674832311350566073012578913120812144191970332,232884070863470617004330085551162554949100296878565247055070573184667744696321069761474859580485310259330048933909110135237745693,212690516010915964745403122748622674975,265863855375867962913309200400767261728,1529966020113867289562653694375424157654054,36348613582981044431769426878962727,5138005863615576079663061997084795145663693828198650871684987123144691958986392152203881452156807586909363240,38944762012252443301271327436413996,196739779833645886687998519554444139565,38944762012252443229207136328719406,1077386674576124398236226369947043650408325904747360798692092044487937478091267068500795948925796590132272,81210161378834036192471737528937200202170447358564879963547528214662356151363624688220314657351638065,40288013329350044785715,5138005863615576079663061997040328267200432210558678615172288928472938195305628929018580316227027673146301493,2297891170954439507351533886523,44715231907040337173564,1131140548388391699289604984680686313083245396680992387529691782911068482999590931189937008764315160910910,26611551462829402259233055093005384,252563623901301424001135972223662070860,25151990502771689855203334876339280,5138005863615576079663061997040328267200432210558678615172288563097528863909614171524653310160370778062822484,225985959905795665316196373801070107733,5138005863615576079663061997040328267200432210558678615172288563097528863909127373882288010060079819443510358,2198832996892690588942999854169,5138005863615576079663061997040328267200432210558678615172287831989783935088818584410121433240943913857031260,45600675622578395651168,36997254528935653899748888864332897,36348544258338844324355649970379878,38944762041267400769710189517479015,4991680133381109779898933353576,2282720743974707281704133901520586946107469096820050953555284340832129863127473257,1227449572368795035296191383768454576632936236037024858851467814757879051504888575683315092423211527281770,244588255926579839505733129961919257708,289791500822561956476607513468725763181,232140616978426982589832303,3179183572912907672899575454836,25962742176372263093368073793870965,47371563053654512606338,2941594590952405942802891414661,1742442458415276322546730273846432054680719,212690516020836410021160769756261555344,2248360270018290800717692247187,348932653486757012514218377358037032085,42593733671128260689424696788294807,36348613544294532688310568200707229,388068877769407265973050532,303082807343615355796389580022659456166,388071239078751689385286824,227315350279702071877889293716518902953,1907786308513551294499472060835123650143029632029206503875138135528798163547754271355221753783698256551575164189649643790582897810602,3773497558581160744200061099181,200723731917054684432660171225414704302,42090544034738799244599803879754369164905940668896695215491387908894956458593406391860760248120690970856538610864,446099678294150901181553850,3169277632975053034082530237627,3169281252668854067275066940604,1486468365370321746775119793369729260952765,29856964834787578064611905178606782,11195665625187754118371030811754408379378932928,3248491284247627533779473308865,36348613582981044467807019185249475,16714508171728172569941815892155588,4991675295168948019971099368645,4753999269073694484289868012742,4753961791635416667837070056647,4753999269073784573876213423304,4575698425240308019120022461641,312791155741088584236437163720671298327950090105207349962726727718183769522766193036647538503531637152456247286537418,117294962603305992483205987340398834979784388549835,5659071313057130610650765267473341650385025889959105323819718161693892690216236218673041622696642858591683908049708358860,380175675588462988768275641928414807704264011692481741,110356576607101797107680383093341082296983585299662,106865794048233695948780820208650377383314146775401430406765775,16054312505962318155676734016535345414618241103782090373945956511756889113767603059494158055087313,2060145019929749903983484869842,5278679097571677947133996211411,2009142084206554078047524597867788462300372,26936109643868155703786464212032733,980554908393378670689491459296,21294430418506025786934206514259845263562551551954648928951521,194748884720298308927348689736665649560902680288482,26936109643867417779956117622103268,14317769954312973076377648522259798264689827046,8762912169371864912962428359253224,4516285765835365080511121890537,1165254444261573980250573286358040473246955,960849642111833397276346339593834567287377904118373624,8032388858218151860399957738626299,45367528243378641192497200280960829385933780129784553833654951376363527599359562410747446760808247944506549988091730438757628,36541956938209240966662420811506031286971317460222,1069699889406013868998261841153,180781498580257865092398186884493483266,1486409877147907927196495103754901710281988,22068044119972070678404813124017414,38944762046103104174287089580907783,36348613582981044413735236354481417,312791155741084104200540685608748149266670709404030422726187798519212647530606011806291596337546919840854809799400714,4753995642296361760984998616331,32291636445128713828308099138690317,24015393153007870083274670648597775,14318020388172696730525442357800960131483147540,3288099321908715335158465961238,3288235946022119232128468524312,26936109663210968817620531005496601,25962742190879372658496854553042204,546329209269126762632302446688593689638892361587204096438724304160,750430433181945815379398576720712732711729806218020373497479961890,371662855671451456625300481744297576916666794891197047691856210488409158351869774140982465268455420634916127426731325252964556071,121319087369427323371008308165183199401885728611626,12358972013249248286339006447249670580376738556513280630064,265864829109788672645582608886605028658,204715715527662235232439632857025092916,24461895493834511458574895548185521581964666736023546170881271287598034585013300440604403121203838046469025981162632182340917,20991079307324637792469389340240647162561179397482477256908322441845298282309126241563226564712628372838016830990198711098678,38944732330706457938608985564257594,26936109663212001835288658742222139,4753999269073784576075235335484,1607513326817116816081049305043037523398722384944012609,3387302585072822131430645243204,25513157709174282682218376104739414928141933905928956340706634,24015571418791378817272311907097931,24942182574112806016535927102084763057045329491533917879833476386023037466185417821588254033361031555600329429137383882665297006106352976,4575714142751846661379248823633,36348613544294680118145767288315218,22068687851214777970012095779478868,20991059131031232269562207427390532295622357065069577685544836789533001064678431522251057908498220131496242260509095104716117,3248480404210452950499029425495,4991683760158820860556136324441,28502225811452361162832354720013255841776448675163,1548867143651852740669287473499313511083796571905717987015532487445583715184809038536758365892839112871776918433370319827246785358600847805750626,1017796326450663813898155357799849828476367701811502437,220665883797433188635667959720967576934,244588337076025294740530558983204150633,29856974740725743986936147869998442,344805736732580243411761593382947792198909465959601727205305449725720779382543754420907188522236994305728871380655467,3308016377443467717804030369132,25151990491888110851714699422801262,26936109630568790988305223232167279,22068687848796336359231651895090544,180786691213871154472293705198686739825,29856964820279729855037263354240370,37484250257424161011815332364721523,74375002863887123807072184380672299585534467028499235249246001853904551266538528075211296751673777525,4991683760158568623783234215286,14274088619337862504664399796668290998189956481,29856826164950110480574959842729347,116933601584033243986783655093547179947382937165190,69453621983530474448793979524566725591215349006178900966628135981033298589715229885824396588627369387,24015016766041863045010915011599791,2896559281503001531221625884028547244301744,13070103765463135331502226614322835946057890073998031691186,289791501060241607873256039778228805059,24015403000916268444427422236155332,34014232647260450506971616765847073281657789413167633436292456676602256839,568964071289081647681777303361503971185716156031811185057044172774088614092036105428969214005067726822887,29856826167368552865981135899106792,69453621983530474448793979525229333714986455341728716361494851354962462038313087138550709513300844011,312791306084559134549379643539524405390363637314137832703205849889755284191420528847783808064634104902453612765093371,6470801917286234419187434711976260531854286231785443744524925626916351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14019548536276293744703808248920059460309452281418306299043870721347984579304015603056094027851373667015620604260054574985294598285559394958774051268683916610339652544158130805781800324405239713102360307513682782572938438299711183214806702673430568672529259940436347843137324209421153365584843991727122201181997335578914347199864395081422981737882939923161894750308753189388250636443660828388444074845116834252777365468050886592622970752169122953923077769907510654618671220501127536711018442721048695293522555632349622703597495154919250303013047916964520823111774078394296121206128890208481129494344854714789177420672723063494758668026191832295417265774176073425929293158289973089663678957537476405022914227436045446528833927350120254538221742368801765291207313129908226113622314123985663885478445843095512184821384756882119259502379504174163762946542305507341948140120402444792356669357901164550057677507722301107874117923268321692097622956313358797127617100800486661296064745545180807618449758040217518465540961166627139060122847541438697268614542602967135825475361257519134001765131793419119499613632390608853219724669929029842392228641114202385054555344520621493039333128585221411943018935626943422549274949763158642552724240523118707596061309862673103599160852470630886811197852912601004830534569154550949211729147280865887121252600620408162535117365140078625416501042142917340984688878508671872365435066712172122705400880380517347918389850717023451071337724725405366407627133551415888296743358632767226661544017871789366160912071360215296336558018713225647475368530062084437072877160118927472114301649942369979654831917936866832574103236922449490758074246222251292638404895848798749255265821292067858883879732273816573263990044569636566587143174309992834454397734329758542754187886309209491245051623567412736657337294522033164071767015064008513304075300505168060445516480996663317031904914343371145751602260243722906421695935548543064106785010901567445770672664067447545463480311089030384132914261334371470969598838189654879277631527859965368218364305533240200726526486739708385151914762601675826799930733644012381459432162317002539942620872932723034730175753793000794939611518978427160665770530441592766608598242115397257843106194852581099751123679992271068522543943794087755619029379148626669218741717598959209175179483003233005840328029263412021333197135795145178912635878801019478632450984117148817506989561328316234006245686327286476389741072936903174975080525243409513828930989865267703184298437512312399455448872491320770296694020865630811520785578686355316470570629954670616479554523056214318291465664266059395784387660553655173843813829782720534224989008983153568310920190592208656655354409955611671622901590668009640061927181849061007129767234001264897542174662191539520326621270246016421738535048589568798265317153206276579653926148426537379259144755703074146239614395096845119538893295383997509563369799720978743237046607210963141736356554903086661769751645683588391174215459555706280727708136771815656910043741942547214006467405190857295929470535421819077858994418348575549238463123796082204313299347350893690386774939780016769763859749663719394288935577368642640557771412232843329463456987483257584892564039665234852540597880039390514419797027575572573861696023530728846911626461577501883085002520671717286324304544429836415454673818332903130052450651846402564581018403016899789266546955009647018751942039311179697723291895980005848519750554672462452841288972380578566121409798502860147672195099286740212946770841780190398300741674500520456599561908378606024966452594260097127417514449298847600285268233902246771442844966784)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [265862394982954168886102676221156924962,121319354978374359577964099074269142554329829449256,26287161677905389636427190722731572,1677031148742571843706129654745170036006453,8478225339786434884097833650131213942216120434118501711145372279302145708434587713797376945790547,1644328811864511974872352122678598003039828,33207904660844987031126,109644420801013191087578782792281335989603356801578551632511247854851065430904472570268171047014604376,354245508532341465924518042068999904857,25962742176372262967249692041453147,36348613544294680118145767019421276,125703770752719159187607211191646153839816340676191,252563705030939839641123597313348869730,4516266421989107470929956740715,42269215107799165185404467014704748,29856826164950110480574959574228589,1043790503443457346019522601433910186466484583506049713762019129636560198672670573040077408207025284947656,180786690887019920381739585985157635810,3268310416200443119517873315556,206045106109543777467506041562559913702,2955837852689190048159930346411853722348327966061546880128586535960867955826265961587845931170750260745621154726917939811852283387628,5516518345920857878089835912944,43242859928264339102089824987946737,10348721929557946407712505632402277769360350966,26936109663210968799601725859733240,29856974733472189105285956805893882,40891843652660117640569063149838075,4660951431707867745096028784556703632691011202997497400098372336955888243039018808396319668258095680893067004,4660951431707867745096028784556703632691011202997497400083398520993939622044534606587906326772920581995208445,568963797815901824352542576239831986412476953490905444347945841913560576461699525342934955508308472078078,568963797815901824352542576239831986412476953490905444346117983519772672567093475548510137300048681213695,69453588600573953168034982451151365528866815611682793499281980409463723812055990626940296881005240064,568963797815901824352542576239831986412476953490905444346117983612330140983586630068484482425019774902017,69453588600573953168034982451151365528866815611682793499281980421426775774120233483074575819375484674,568963797815901824352542576239831986412476953490905444346117983612330140983586630068484482440415622045443,568963797815901824352542576239831986412476953490905444346117983568772004175712829371658324868342376144644,568963797815901824352542576239831986412476953490905444347580466504227851381205523328384066869771123138309,371894615992601448418451267613406859811511786458521292126550782986291038573843022253236394151996752161914988489973510,371894615992601448418451267613406859811511786458521292126550782986291038573843026241650647294933562026597536506158855,568963797815901824352542576239831986412476953490905444347945841913566558636737476657991042607075888832264,69453588600573953168034982451151365528866815611682793499505107655463856486144931060719379904808984329,4660951431707867745096028784556703632691011202997497400098372336955882798521148073380904254264376772601683722,4660951431707867745096028784556703632691011202997497400083398520949332685800050081237865053913356776771788555,568963797815901824352542576239831986412476953490905444346117983514326825468362675215895038171978418724620,5871925420732398971548054034549582400425618849224290582212575374672436129345157846135905487094620619909734157,4660951431707867745096028784556703632691011202997497400098372336955937249016767406674722181126848656468713230,568963797815901824352542576239831986412476953490905444347945841913559911847701632883375154097494603964175,568963797815901824352542576239831986412476953490905444346117983514322837622076423513176733117274505977617,4660951431707867745096028784556703632691011202997497400083398520860135150853350867738690688935428308852645650,568963797815901824352542576239831986412476953490905444346117983514326825468362675215894912068987144740627,4660951431707867745096028784556703632691011202997497400083398520993939622044534606587904998571318477083221780,4660951431707867745096028784556703632691011202997497400083398520949338131647473360302415710386792496258719509,568963797815901824352542576239831986412476953490905444347945841913559911847701632883375154097494872399638,568963797815901824352542576239831986412476953490905444347945841913558582619705847967502250290437007974167,4660951431707867745096028784556703632691011202997497400098372336955888242374242511596024676360416694670303000,568963797815901824352542576239831986412476953490905444346117983519767355492811438928590726836182528925465,45397291991284356496392977003589704566834934870424962417791837636655940628910759116468123414212190837888327458586,45397291991284356496392977003589704566834934870424962417791843626256007167412571351855074589756636509883341053723,371894615992601448418451267613406859811511786458521292126550782986289210715481902121180196087153042905828886329794332,568963797815901824352542576239831986412476953490905444347945841913559911847701632883375154097497288318749,4660951431707867745096028784556703632691011202997497400098372336955888243039018808396318340056493575981080350,48102813046639812374921658651030179024286669626331945810085189132275111087506791511567211580339579230906235330335,23139521292806531960999094111772157040005040356817368290131117849527243525308538392588690770694037927584818909094951688183584,4660951431707867745096028784556703632691011202997497400095379181602634553862537661858916720633840331045052193,4660951431707867745096028784556703632691011202999104460754247949647719424884131817156855175265394349750460194,568963797815901824352542576239831986412476953490905444346117983568773333403708614287236080770223303663395,48102813046639812374921658651030179024286669612845388449485417469316596771590216001263296295246739006277942353700,4660951431707867745096028784556703632691011202997497400098372336955871909485406603350072098075336851912236837,568963797815901824352542576239831986412476953490905444347945841913558582619705847967502250290434592055078,131516928048843310453039278800765728655034222532406995737352815267485272612918361440879322818884509479,568963797815901824352542576239831986412476953490905444347945841913571875548720616321482657850712857354024,354246563187936337726579473214343552810,69453588600573953168116514558967428335720097422690288017748088501264267354549447451601302283396161324,48102813046639812374921658651030179024286669612845388449485417469316596771595533156694788042545823930312997052206,29856974740725743986936139547647791,10055266896298289408726191347580591694757680215760794865206988628511298130554141565252935681956350029690150725,44045416305798143902853415728308541174578338455562761850008144229812653119975126194378596293357658728142798219075011532136262,69453588600573953168324035693897430954705778547385545877603870801907220052913912840440484095422734151,244587119963083185078099521256729911112,187573363335453838701339938587221423985388315815812731857808413962235878064026223062082030391128609040997635470985019223311701780032793976654,29856974723800044120091452316819280,220665883797433188340466011341791076177,21905774882800077508576728863317842,42837360299877385333459056964804435,14808816497495610552173645066480677532130090836,28502225811452361162832354720013255848373518442325,244588093548454721301092959734627475286,70273907754918976570609226393349093375404600204098817781418675182612591155366745072102748772236369751,212686865177187307444816906229660819288,1034939616673148789562723834244532951930678763930436509972400758092691246846231381654613630809,36348613582981044359694239849684826,29856964834787578064609714208513883,568963797815901824353149726981179521557197500432014172153118250431946410237670719229345364343607514996580,1595382863628683746732840535666752228087485845148376949,312791155741088584236637343245070980961023700319988444186689944237633226798863836446101868741815849202811884988899208,2562387610757402112352802745832410196148134927600580817331468317071425530057103175787827082923950997750008020517053898716,171958921685603435351196959488894183216430491384605828266398348747444627289110895090901808064109760796478075178542756711117201392,3487737932268462302069579250962981016514297063902163527695380981244050043589438468038092099846075659384491379381158951582931651292620786409820350922889900433407]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 18875038709966323679565705521014787748420449358546923902266213115428076958369124622770692995148722526360301347410117288091909464364191024988640531149781263486808716435758574592579934147963350617595565524412678260371686854043420264639440008469225284657858831787602441471872691473548259936741789972707024515892763832785642248424834316264870078637270360840207069955463083601225608607196266176144934187157677148370591063155583682747530776876264698522726918981822563901872574275551524129822359560877585373431234869445631252407135958742631317413504660968547382498376541058155704176334556607569470982856420568309969190056544484627063769806040902670880290018056671412620652298751161930150744002661724084921118412952946261894896243087426693224640260077816869316855819653888427606603015574126822400966487703270745806183919607705493518634919090592693570040719210467735241337251574454401139844159255830059844303146470081442164157230916641955982998827722282733909524056618040487573733066540944982608066637851838165195503623550554261872769300626852656749616101910306644050857824762513596809572872520690737458730853670039347213810023334760573403283606851362369483065942241336669940140741986237633961485942204897208275747710860825101994010556702018224474424637662772942826989188220265393028390561808363096210357689832004591732207572403354259022581587097056389268583316486501492989486280608399231337912544514559677691917223703115481820124120771235913144264624671706651941929277015060025597831376855420490792025782612065182210388046379257626783286831314676184229815991050410759644137220245064348019628642137861436210888760211656163872194230904938572989641280951169228022460718921042844633426973137264113350798626709581021584240900775939055707752127631283833366341559717110659493872453004055167540610280778051251264868431475927694365955477920399331445857197279694067639031586597829439062421614748338373495527041387149529559592120286504335947217202761702755008894686071138277561230914916892947193977419161180376513150863624957505075154332961625658924157262348125141652315647318053222356434096945080555067418476898624847961840067959378783230859055930265166378757830194539281176895774819946564289733734602909282431231270355576822513598376091743954214384119896547686060842170758625213024622792341832738448777555425132899104719420413521328679134360335923120337263981981154988343692288084976260262333331449678166976033821199498810661597595922109954988476203177649489169238821258852427862242233103210212420831497116504387518407506124341137608169337721214195649463187547643321676780273420526794621589110023404329891853667400578823115331528238662936966733222574946061722858841379951394469818351383660962521033319195966360177074803938432136816487578948484674053674136429086685510312486932471694733711814486497293577335836353252006038481663193181035408635993477965638811215852739214403176225486863355456604866282668834487434104003764006151530862177405889285943623170593119576783088869106848933900884836871247024401503247856497168461390204170289314417292124567548735172040728161813106652505977976288515327700697666046503053336070548624052083513515489802754650906003248581149152865243134829173908022022568552530457750423320796980)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [264596119242419850342838708078596037902292012449537357477057122693724136098698837843648597,4625251086841281859852690202720,38944762046103104120243892710252708,8478221264718500142582395318744063177521872366209747258137494441121929743482808435723698077540599,38182514128550852567826667803088516170765339603822968779703554173718658090431023819385390863719636666193276936460,21696115886713367581569410883856090192613504910596813965336849,980516218044207988565208047890,568964071289081647681777281121279218603106877183667248811026787556613204289026610644719021542209512120614,70273907754918976570609226393349093375404600204098817781418675182612591155366745072102748772236370218,164065735612576550598403197343521080181718491111728,4446855936462437481309919486257,5138005863615576079663061997040328267200432210558678615172288928116011933266007237173745970417179858519040307,656357158089305564959227395832622126719192552983665966182821817804455420166560861138992272872337063732864365627547959,265862475855098635551324653110103122232,5084117238639342385668598464744172008620086439698519423405090758286760728768797112986885988119557466790264963418080518458,3308045404797508479761575780667,25962128096456822784548699386716478,69453588600582905108025832348902007609602496504442621972479971996590643513751536970558025978653811008,122767925149711262937696751333489897750187550537518344127831320044214068779665020293200332096433922376,13384328711061180552682956883823405271364860450836274411512154501979114456541802371965455446417742,8478221264718500142582395318744063177521872366209747258137494441446745405169105841033817821913423,1069691426925276478632840241488,60127351070441838501715812237542240284567804177607696956868000868796623052196991022645898678219454044608330309969,609280023460963319224792335297067995014637834426248663742335697816613061918852798968475982899985382482258,4991221952192211511089498810753581015159913139619829053377214036513710539451310325765833239705451099196596563,609280023460963319224792335297067995014637834426248663742335697816613059809462388311042158601462635143508,609280023460963319224792335297067995014637834426248663742335697816614391471367137542775523398415242338645,609280023460963319224792335297067995014637834426248663742335697816614391471367137542775613490201683403094,609280023460963319224792335297067995014637834426248663742335697816614391471367137542775523413811089482071,7339764534966044779720696191233495796506894077927875204322819340310284477928458760539078095250688388370637144,1747805223165612392653747998189517231202649,4991221952192211511089498810753581015159913139619829053377214036513694203240702482453095832197336074679329114,5159836853800137316764074811739,29856964834787578064662482176483676,334955235183481624156939667519023805859348549138560119646340197475289634727410065121038337221791017544176679774167389,492563259969059541006055933849946214632731639690414190388816699240928219788434319771835475272528220586400233065390430,334955235183481624156939667519023805859348549138560119646340197475289634727410065121038337215745060208472632774992224,60127351070441838501715811740219018707929270642027507416241836578228597599146259206001556244279728442986031325538,492563259969059541006055929785323767720795853787295679033572811827917067208276409507408456439493428586089068584083811,4753995645838190659735422771556,492563259969059541006055929785323767720795853235115511624272295018972091843853653177103223156398305711407115081458021,609280023460963319224792335297067995014637834426248663742335697816613061269815691651622439257282747408742,29856964820279729855037263085740391,334955235183481624156939667519023805859348549138560119646340197475289634727410065121038337221791017544176679505731945,36348613544294680100126970463428970,25962742176372263093370275501613419,334955235183481624156939667519023805859348549138560119646340197475289634727410065121038337215746093298202753668063596,25962742176372263093368073793347949,4753995642296253656997729050990,5659071313057130615134903126915170424354463402021289546277763708529985650080067927064738074467497123675262967728077644143,42090544034738799244599803879754369164905940668896695215491387905971774826970673147083397036405883078565196570992,37023169332942664421262979174341686341215660506029862822114003717235073125706137362584602059377286995734790586756286854046065,4460688102808745235149596245723932246663078258,2562385147830960970405542898851383336867963508919626182317484959512667602487970166098465875679914043841682638034316665203,3479275611749555806009808925782865945187950965,371662855671451456625337218039199448977389518405955422817827664344471248569444659343512248678011605691235234394051296287434842486,80118145535012706937511058146462421381473409736730214725560725775594291693221784395303909389878324608754398634359,66690577303360200516638482261790904947753847081882024176361849,69453588600573953168235096513854806118227155071119028634059746744353938876914460456538623291345183099,74375002863887123928807668069194633445315423347647899922478037564047698356155057971676614901591286140,5120215518397971807012783366525,154207973622649109478481197839203606910,371650791369757827897403438215098340435727568404347291718541761811171192531659566903913219222225604108333485865426771540453728639,44045416305798143866061126387295927440350174398147268297204174637211381730828672075090496706526730364874796160818314997768576,169714663448075957775217938248922604688998581240927265521774018022479797893814069743812527949751563459751498299904914963766110560450544509313,69453588600573953168034982451151365528866815611682793499281980409463723812055990626940296883421159810,122767925149711262755549269892295243193621544808834145991649705604632651876087755515714098972544049539,492563259969059541006055933849946214632731639690414190388615831985395846003991574510292829947212945212177383960977803,20028078284501796783158196755610343333957837198,298447060042296469921267352252467257743,1005714842826434664493459700486171945516288417248793738176225535849363858399884025973585857356375999488460,8238815992434152771530421866360480352916852088371036825660477640353780812126011220236929742822571141801025999,2009098880077712182611919666799948358328788,67492380610020579504377225876357642391057284553299381552442609254425701354704744064953420257092632582662836560375,8238815992434152771530421866360480352916852083433719586565082022523180267881473804732052094365605402043851259,3010986550223916014715573944531279177392639]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 116507436329621304843026427248771675848310807346355305853152203583469442260570308244341562417604581926805268885986895064829176893076456533580835559302878603372392412892518766631036748375851790586584565667561963970796948005351870117327042434671963882130638606330034490479543429494580361582616171424787162770790150680409299136152646654705178298816866664511303798849240979058988948574199717933135407477109360676717576354786259505819832180500833139034158509123399315857461249454578639503178389495780576202927176091639779005872478813465433032021821479498224439572276636894635687673510632555580105475147330913479961103636179851896848182099097484294845838890043288627729755278887069683726579341685173859956787664962887891736755454812429240760644204728059337744520797859074568599089030636645044482993674573276232114366049822281270009664368511500386549038619691618274597929576295986027679214356030834580896761941950055127579341230962731049693579315749263569863674922468730136463898017183651808417766011691264661636520367981139785811072822165075490671797441162537980239296154780538876905563767711935725349087000019828895957251719713461698077710265607870117088408295024731165617188419714064599893227486481345967201460150525277728771025804138807554674892829788577564943731268398455126837491482484966292551390384118797336378570735344471318668247454992669431269483279378714034774139700193662238978660239129016612451904684661671931328637321103153051774886122410805128631311108978387879102426668468210069568356617936112251042959004647295817869423826015868789410540348234605036892573538769900211136673229535539394639627957038888242681535697526923232458260978707070958479707431053134283744540361661963437920340625543358789706540083074264419184983606402024492630793298877437202398655328575898278830063924050683053073972545065869945178803083028190682929952130264600929643204633431523539851001441263838243007725411846409145167491413527434594732526821363668298081669759125699243834079355530175173955454759318665120601829468182819430715610367240842177057165047032146229740427258069286893048928449154198588487210808406899443004075091509978413034905747240354449658697800779759339556619796388801176734972544960890248635228143571918652847193895821997582278071488393921967020445735097647551748245912546977098766606880916786304068506235855355550172502402428588851870821973252529363809329482079609021135551516445195032115582675755335830931125540013203625002593334463388838746080710281142818543755603388820227368709507423493652005542512988985937516978473982942699721775762410826416841457558101932253687584550741952317927027123876209730572324981974627895581012648891042653593520639076516765410881818904671263034834546076154557448977533700667469756413275053614818368943577390804570886252280909205207147558672687518638168135602530343273105007782924390051984928737504815653760733826959112028331202153636550303495746537156921251868036184677608005773330313736633117340481761482590840314414486018867447939362065360207136646667481298954385539928743236798743057193701627318589927957518318570062769421962616557820529338470837390937188)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4991683760158784831758849024600,122767925149711262755549279844172006143880666545535915889815718271182456574631443582778140409083306693,2444809845938492073119463148127756386149066,36997412994932236667391085199467356,122767925149711262755549297937900778180951028031448698225072092562960645075824101292132072769470964587,1005714842826434666980197536490305359366206639673813047692027117314261602938306253493655216771475590718371,1005714842826434666980197536490305027961032614039768183941287037799793595449641939593695166917574450586566,34197051425940439821699289165560932171757240920814856305293380957986347261599893392172705840861475595588027099229364910786643183135381700361572799380366120541936112574899790847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 35290875837595002820341642226001182208275285650762143263549418426168305535023735386480196315645086520905390347613998837762535428957388962994531922628433773112732086006669510665803761729270639223962471842651855164204255984039938192064176461770515831142850528657158619497208234310884258121968219775339766873249083450546858153556284096151609008753602807742554393736762019936779384486369877624140820120379347401768419276912796224974341094808633749983602216320238844623760523440198560949636479388548938481050897767302322880678307336216236592855449424273165571103127037517970572721206602254017589307051200260187214414229883272207899289908914931209008031340277795269511023635218528073535591599368860504731405276555664672019051964898312036309709383359938564430379405909236064233106324733607037489773273061242308424022257030990005835625978395464472442903247037873051698347784542131417710490370056853344217308399502490554662869063307368768684404649531254671063117724273457215243940486544795805287880304389991128867418942491604158678092039948436007948945348239807335310053931613093907781324707065045630557756682970725731593137995750045648317326323194747824877411124148104988390071408220859584396972691040147238282960456408197668363648382420256087552308826523579206397878994150357615491467174994855399576911694016074397608357447816870721988901711342444173524421544833903185732852064457161253754385951960894514069187541892949625940302496369592600490608530750683566545376294530880645107387069897949941584388041027326513200571529568729293734066272879563653180883138814575098031830756521166382270544144813500603553827273431834197432905816537739766674535544336921207059446036100349198377723638199979498746621002826190789874556281190036132140647470045210510347162650047853564536824540838374969272696102518901792360755301105625889917630424139146126992035580491683199323731953511068734984077247842918653040286463701731309281566962679928778246405158076398186468472501998754839881578168039124498535523531932761022622673105273435255496006403310227128070502551247393097570333495378801217335308467327366854322863608809630738363804252905118132923487646875307702507071249897568704509880526828421542755187255311008508047809188141491958653100266694124341572483915314476519739560022528991292583290441385472348852060671495271852283148317828503564883071823537579818872885570856951777648496687971230082988613530348774659741764882562167031958378586125623451543962570435312084200435585812760875336525273103114758349792070116665347914810096879177299927462642725659019857683707407171685248841773887580603194542925008863748981397273363258177194885172010387016305254050777118380518327331061124748246897976260040807029607133783340086109376817176290057925620060851594464258436944632371810709060777025812844945)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5871925420732398971548054034549582400425618849224290582212575374672436129345157846135905487004528833468671169,43162235423795835588514793758565587,1829384642090071182780701963488686728382431638372453242415930414268853740072926722132889675197,69453588600582905108025860392409047713667224671139509857879087617654272467130366461574253282695685566,7871271285060102279635743385105254143241695543465340937672,8807603649199690506409906662756141735425049000550440135479642773814659124972360996204282856677963668262069705,26045159289359772459622784405349836,29856964820279730287382827313309134,10128658852009971688946112448237445625294299866039639471080014337830901760753321333685790913471924092889310671,676038921926664721323530662307590535313145764245246962962909864694964529970771897448364736439478655000054035275425234,75759250501384472633430338871557758568378106091716480166256125872292327680797281339026647330730826293874331330003,395289557171710669902494113511256797386667881899885580748614225190792812829479697261456959419019556744299576939357656,1307903432148442742881979950086848770447846119103968392795736896287398603143091773530920035805,10714344916160042964549467072560217449703470936833831778816370487200785914035342681601130107086313,26936109630568790988305232090539498,87771913553183071965589244210290064298229955994535492144323187061045062469544245916197703698889156081,39749228335566047665807439645464552532212203321836604487192896451649953826909976790216648258554532647802484921311367421601274,12912710602442622733461114720020463637566811423374901713337402258021008113478979958709578951473015111339187099278816181112692754656024796727538198015]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15437371600941588071973691815616772614655455737649076747282633423999831820093219261363220910161691698607800521542834492261503383376033779449594019972524075247524024500069584657418235174685199598004994163697600407824920307171164283322070252087694410676518069804360888479094689769544499747988439654463361100898329346611287163876320953897270609992171562153125692442334234417279663877764125289775266493642774175407615990477292884843788890978921309121464475368887758027956067230126452077409961132525893494137990069764214015415742752075408021936350239385137467898318483171929186258136220807571834572005214944364786986732760718124789579153067428082972726585909445074032371237924554952183259998796045048426985568275716791447919473538911713460161832405355382213874033762530493304595859103559561208076396307359992882295461591667368661631777207495015538472393040782993356542448096428877209231709754541550400609646528264201102428145871385371128074371054739877873832610667058318264738265326586748204963489740062502727073400227502210484027290908637400627297552879042969748945323763758651244789819096909698652968248856928765293394803219101990709188339738140052926215608923849899798505422525254640972206034953567837197233735807367551949212778974808052051734770119932563812863231589276261940793785289561116547641092846760376543452897241152549014555382772028077042380927563822821803977826051034362000026271809045759539890503996477894840687453865986739270740850314722599383940306671912596108266435056974337889779893733190074728632994742252962940734818347524727196201730066235056964636280018091007193643096871883301142188414277577003300851217537089804554677540184097139450438214874471530164232639593801804090158958367456281272866674765102027517590489430265721232660467776185732996149750619389875582284010479939815716048767057596223512672348819297130540928315968383610683383652585646963688152310760644004106938627167919825673557111581950140508735366938160830565312198588982026016511686959579178900976008233422983675544847742695822936019356636303899854130328830969657428139055310947733094904389739319026838058346386928326437181223482718284884448890678821644125995570717141364711394649860176690548796092896631639380511873265977026973924284304629879978636842842161841494775110220359470949200320006735788343539477527095522834718776339438364495554033798416027758851621766502134069548627497080338454987664964439249128748266133416571321633369922253914318244859219880609215056852326163388142007974670232204172698085574789407340206218051180849639283906073112129682086808529278357225649954107111954081167144391654251785672211989508662038793089809454349629238374507737644929994844869723086143890881702764122619127714964124929025131190546601588303181854147106195592906826452060481126245721910764407102012196330333322110051711692142993172099029)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [592299588153683067879168989698325097476094125999853305307055111004415339296146450709193424477889295891446402363008715,492563259969059541006055929785323767720795853235115519851192479858405181265371330179227812094131807756637884511266657,131516928048843310453039278800765728655034222532406995737352788030274086465653551342242067458323228535,1307903432148442744695979867255885919153255729593973562253078459234132127333512525349939947387,4660955911744899035613330712261773688202853450181803275698522371840540658355011288715053242191157730279008124,4697654129345482357603314404073353619880968013054091883461572173402642713054721064358440857997804103780116349,4035080688742879955721924506508110824998260030114542173671181868348816472701996374006274753231044269682713354978789009278,38483182632078228504776863428508759630211054275691567155842986138429458119002076469624132263990283310320672941951,38483182632078228504776863428508804094373321405110609807101229474586073774676188075600723415702542348962454677376,4697654129345482357603314404014065355651802972106999175598426260680333726455341033291161790903025070455760769,4660955911744899035613330712261773688202853450181803275698522371840540658355011288715053242191157730279008130,4697654129345482357603314404073357238383756670957073310042725785792036843035494363901813371457954802445690755,568963797815901824353210435391300900437874290359434183844317615915676226124146363763794133487664391890820,4697654129345482357603314404051119728723013371398544056838442768663501533274635968821714871575982397561350021,38483182627598191473486351597986787645419059321612948564996752983780138351809582012620414037811489351606087034758,38483182627598191473486351598047481220580979625887937352596081036038285753602383268072718389078995953768772773767,4697654129345482357603314404028887647699876606717479336364240566794924840492246710856911323017673422825170824,568963797815901824352542576239831986412476953490905444346117983519772672567093475547181809575163970299785,75759250501384472633430338871497050165496052058250246981667890906459752467076901978987528192926485534961668564878,4660955911744899035613330712306237850138523796697045432974197002361107198443337891479026166491918487232030607,72151889094243864628509955380873435802201513086586081731932322418871792197928680256088599255552416281991269427088,568963797815901824352542576239831986412476953490905444347945841913560576461699525341311479878244945209263,568963797815901824352542576239831986412476953490905444346117983546995927183823364277439725670295786334134,1340496007769794522076274998270435969730079223892628542263256706423802228129725912648874305484,43567457720965612307584063237171150,402582038136814802204469201,69453588600573953168086865451632367282413577003390865156921258252248359224382274217376050701878274002,72151889094243864628509959857693300693917770877972224037908367982267810443362686169917742711209599877378847385555,114986984616903744181629592602182526934,114986984616903744181629627788702099418,4660951431707867745108462411975973963688770162586088162215308103262131609474374813284981532993750782280050660,3228125138764376821169998043327246929065952843281631943438207226787341194244142310962140184319250690420641715691567818751]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4332008199718863404248814178664459759780994707745052793813329515890920317707609565029789390598758050339699579133478244541333608855757648618475211597335343267240862193242913618336901427382738294803028802429201609850498492181212802828788780405686124339585584528154616646776853948883188355355120002943196078606547839358116431705592369568377861884893344308571465910428325108968907310328757963317830703696632489798093788692249319505963293507925943739102279787769453302935679649899327449754545465883866452248768847347397086834914596666034894472657491214523106909427284343534207817820336984627606611884142562261633342974820533245292227042700344923980370589001866069181054585719320765007429949996660771661264313774524278419922122491687417284645443255493264274015066842299318758037797721741405305223467734623038509130294815141883960589810042542909908396083104178694553249253024068080432797388072225689930656062703018341609010699459770833156236712917928076178084142426793683820693207867230401808157247083043003683464998138684169739986169741157845134479493307649228629595841360448338849714476876586768446809404524114291548028073674172027379117277405242638378230016509077143229437228442520690699345837087547396129198650424277275942010971194838259820069166806409968398574430836435849529291039006235282826739535671079631984670609166809316384550170088589875161916119930263805733663721406680253361109318402797493423441231779086599985738280360951555663573614173731646122724063522004276708808372815793574072227441705216467482569652379224053556049460456085832701699737039834018645333279212497853745148274457811709957489660679929593751403666003368284994166596103798468206446297745184628357017477225151828655296172172459570291877394308788675077712144648790286100637457270549731589957761648348056885734331106587688510052008665934509265060677800415711236222716720046447351295679557213570615227345968382797717226748203097843568822132090292860762273516232278683143423375685982354502105928738514399638404253525427410612623350732967521404550957692782615718401526302179443083918769099914082180249883251533060110630515107206861467105528135331820442164212064351882049565551089786835682917532573261857375086963022728892692008334906448844253530234823807274017405881480311720872494703851407599590667018568018885781756252558326283643684628722246753583798053262991976808245346214016092139293954038586665487248207534747195615108589959347364395831608251986886714241009792005506037024001174023671714305356695617909094325869711536529418760677115944277563251254820908717525435454776679542057341817340166485546484321024430679658699715029298088521489111392948343925397645074969071681245828239370752430759664667656985547558190621752312329158612005175097764727945512031554208506335661778788340967940643441664012741021641421602261785979009443298326551336889111879137859972590896283273725498318922746231744909047277420004127513393113188854133441777262944)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [60127351070441838501715812237542262528409623985646262671605717234710851005772995247461631662724601961958898509926,244588255926579839505246684027558602855,38944762041267400769707977877268584,492563259969059541006055929775874261978592615262142618920479155478342900029615461646049987464957673595188854890014825,568963797815901824353210435391300568978801762950333216182791520826542202844772536585006175209779563178091,4660951431707867745101500008149753434206321355597962553563137966655707829455334905304072695824253746057160813,8578357880239132882154445366390665335100766414477544473481642399230609675605754292926528027207791,69453588600573953168324041121651613953902439027275468159849551423937751254815352190014734466350688368,69453588600573953168324007649506751638678521010778651905712599765884460053941893545783604861852559473,38182514128550852567826667803088516159004874256833396734935314166676753375554422687389293932034089307844200474738,38182514128550852567826667803088516159004763774955498701605866185439699482400392309575386305201171343540127639667,75759250501384472633430338871557691872134705397587916189368760868057404197286113930061760603162437735911658727540,38182514128550852567826667803088516159004874256833396734935314166676753364662063226882787555914008574662042298486,568963797815901824352542576239831986412478599799177001937259944776844283411831604625781435711818855196791,312791155741088584235636062642901124374567025065426136422515379435824353805765847351707939356882756128445831734995064,79967838809715181610926131388267903811719930436433472656231808521888820483697553229419602669840422985127631628409,9853439018091163115704439108794005329648455670420426613021027771989691441041234348094891408520233010306590842,9706655106667798538961346571494671765437475511113656621101822086268928376971571320378410221121184966367094907,9633263150956116250589800302845004983331985431460271625142219243408546844936739806520169627421660944397346940,9780047062379480827332892840144338547542965590767041617061424929129309909006402834236650814820708988336842877,9486479239532751673846707765545671419121005272153501633223013557687783780867076778803688440022612900457851006,591068576128544786375659087863699933594479556852854696921037954983777259957166633208686954542326232333120949121558655,38182514128550852567826667803088516159004763774955498701556829328229476928369808367633903426228365072481174792320,9321347339181466561678373492335276341360851036774715299506659157424426528888561596384151124831013095268788353,38483182627598191473486351597804647607242076480524975369094735193779398189388495442222299831277662251704463239298,38483182627598191473486351598168898024534400681322374476624144988774849471710771602457014658103706805180439832707,1191613656427192413969727328244863507326244271344445235360293617622871086365320472801849628717281479600260,38182514128550852567826667803088516159004763774955498701556829328229476928369808367633903426228365072481174792325,43962784309699362827984426315038141711442030067289565373812012367189272963767654233871335519778091562690860023442937980496006,76360514105272211387537064121382383568011891227008047663557049158417204965942345572140745807879227891699907930247,8478221264718500142586919441324014237371756764445978995113829662319854185354188973137589442816136,625545331550389955686970664329497124259238327719360642396239009158574384798242441026816726234423181725308074443516041,4660951431707867745101500008149753434206321355597962553563137966655707829455334905304072695824253746057160842,312791155741088584235636062642901124374567024844435445362550698825115855197301413356057945708176428905600887015188619,4660951431707867745096028784556703632691024689554857999870033467611908371039358149071390427663521464182745228,568963797815901824352542576239831986412478599799177001937259944776844283411841508146095718754018048190605,80118145535012706937511058146462421381471974119563604926967193019428466424222470375908408421928175971593755928718,20991059131031533011421844481397932121099903529169839459614845540559659734625367471211732319063006171782863379004326043297935,69453588600573953168034982451151365528866815611682793499281980416110431787583573508965843488261384336,69453588600573953168034982451151365528866815611682793499281980416110107179895813811594511335863462033,9761699073451560255240006272981921852016593070853695368071525315566559948811735192651478834217824600539113619,568963797815901824352542576239831986412476953490905444346117983568773998666763425939095790637715392931990,69453588600573953168034982451151365528866815611682793499282023980229820238581680674465856986370123927,568963797815901824352542576239831986412476953892885169666470220922171202651438187019981965396304092833944,568963797815901824352542576239831986412476953490905444346117983568773333403708614286645784975260445157529,568963797815901824352542576239831986412478599799177001937259944776844283330711869731489037058229043046554,4660951431707867745096028784556703632691024689554857999870033467611908366386005458712917325628035273962137755,568963797815901824352542576239831986412478599799177001937259944776844283006104181971791665726076645124252,9761699073451560255240006272981921852016593070854097347796844570785595649536033076287064355209876676699859101,69453588600573953168034982451151365528866815611682793499281980416110431777680053194682801289068390558,2562385147830997682058330625170646010876453067525615168414953847659363327977107211449605626819893384591489307600390039713,8807603649199690506409906662748731041713860764043331592439086747712049845953760000105757571301457227965114530,9780047062379480827332892840144338547542965590767041617061424929129309909006402834236651847982501101582788771,75759250501384473100697874334212965702420158691022129995256684710917335503886676166945895457233252275777165174951,8478221264718500142582395318744063174910499952597997253330319875013411107297432860285563010394280,656327848222824095232090588335820155957018411987465051561715245239104701542517155711341973871546439457371469790685354,568963797815901824352542576239831986587723189649377194011410527310243357075710955167423785825279034894507,568963797815901824352542576239831986412476953490905444346117983568776657122754995770841508175445359700140,312791155741088584235636062642901124374567024844435445362550404585967989727913185052175726372453751530287395481168045,591068576128544786375659087866684358732058805752828252735751717945278529304885320224635365400410755900719739982424238,72151889094243864628509956873268103851735817813961343051405879620478242179798621621423733736726385412617422350511,568963797815901824352542576239831986412476953490905444347945841913566558636737476657991042607075888834736,4660951431707867745101500372400168011217800008461714955889711191136804233026864747770268567656374705217185969,91052789640357589852147987599089733396000588060882565663476031811687846590054438590840948022770247858,72151925796941502243122447249533220985846789902425624885576443601736281754718518398299211759348034820263496493235,410065309495358600155346587709922569675270041547056009887038411462568940470659589390002829585555312142655526398961967,568963797815901824352542576239831986412476953892885169666470220922171202651517417600938326903101277186472,1633829188361960518498931177401386424921490672580523362354860931130833135295646398339283528115,69453588600573953168116508226477120228442011518844064132830042395475610529358868817188925973534452149,74648409204485000419354220895707573155851817329183472390282768612457152310749363763208280253826967991,330042799737249488999393722,74648409204485000419354220895707573155851817329183472390282752263613685893701485204796824471468091838,611519768203141123435349777577636439292738087560671005821196529670770645499907043625779206502154210748868,611519768203141123435349777577636439292738087560671005821196306543536608581513719297742810588436179823045,621853948683808031190804031681407293214660575978538561038350755660125415101984460981648430228800855311103170682399224,70384891618877334600315896543422782123024737640782258319277652618527005626128306852750858877066715940919147069128045148935006605391587663233856879831551]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 522056086515293173592494744735555180780007343184203937661582986460143819818119929242129948427862848197577609682966669841252306915910809950057721058307391596479039576743917009252427554682252994940707900696139683843367063559876732268533309282504063213170076092145970090303885234069683714540813187804802703556168746595567570764458488899984854898580097918970952551017038320693251948428265934477173967187526073766317032251881337596420416249262207813001415536220757960858932371073074369556723432108182344276155413164134556603646957096927700615377534474581947975824899470660428296697798566207310823725129677957365148043929513919074476679955902554607706790036231612095085497356508005323106213003130983837277415241860615397771242345749300092820138390666733001907765402452275454088720665230332236264308057909236163435575731096874204612930402054067562380898800327287836314923962722584044425160710405836857549134674193511734572371789722689614488052455019041219724397115324637559939768969210564451724548174986957989719831029753664869179997433577593276587746802300682485926307096391223818456136023344432137449239075742777810299641907925332447224142252334442246435156556198934628779184515584881990219868134401031141585603048400304710544300764884856992677855182952671984225176047004802526519512753684740981207532503437486282328397550442583171044660748884245886684205722948893474524618012197309119151128060445138856516351817518924707968574547897383479834147565113303728304276358685973560810914369890240172793870346836488383872894595836810125083687098732471465069388722555615391383317703478992678035484212099984549648673819826585089381801887805983979174502407843766775795438631804254290549510839126551453683132405079788789264507760500473087726296539550096532086484964684228063800923979777033817337432370669830790898441218062500286260471899578310966400353092327470811499390740691953219282059392293156991166398526274035406598454386395434187278753549216534517835875312823318155959818949630114980228413142659245932593851995481811830695725253061375205334319262495904138321045007331593212352962510063218885370392381512971689509106132391695840300009664950514356964226411955357574124670520203708206278398748271834493813500205488525406764803147083618693161142771504662368145986571529745041763930268402600521173773322632193259785413555883030830028765727000806238812959604447494175158660950109381674875334199457995059322771705121995750916578453714105355971682818635299076048541014096656995549437615130730624042007811753698716335228583188052798537427274631218180884148165404321775201017853465688947962643656777775921662025393858922225269586364519446256998514170412090028815134486551421907626900122916728150103517735991913642301639421624016417804633377054830651185140223237874917240956268516817739066538959419357955069028109819080550552426225294076201511865258890366050850331427330512761392378698904955323624472491628353995702244878606488853035404606682448255348350506716910706357648105770292108616515320007557423277133706691426682616612309063342987018073074316616456887668891256998375525838188345333075157662484932732943109094776427958145305359285302186258204610050793960030115028667706989145124353111177030090830495588391302232898427380066553380)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [26936109636613862862281541545405064,38182514128550852567826667803088516170765339603822968779703539200999669683774924017074055269234597320341856561814,4660951431707867745108959735212383750330925554708266761351997572072009263014869975204319569375246990794926744,312791155741088584236503844053336631172291048211376277022658833451889633505952688817416635107340168144981980505811609,312791155741088584235636062642901124374567024844435445362550453625825662900990748763075823255395251548824376830962330,4660951431707867745108462411990807111797389974518726135187707004046556212283053330861885629649645368495942299,38182514128550852567928533528595157299112906477595684219144274845545064561276864730128253431983076006218705250972,568963797815901824352542576239831986587723189649328124220722007766361082767383405472868137817605253737118,312791155741088584236503844052839307935881261569220891482699404427318944053224261205552145458767237984092369077775007,69453588600573953168034982451151365550259178423990249538662354461670848458611167443480431585499654816,69453588600573953168034982451151365550259178423990249538662354463002510363360399176845228538106849953,69453588600573953168034982451151365550259178423990249538662354463002510363360399176935320324547914402,2562385147830997682058330625170646010876453067525615168410013316151890489663333648418275387798868627433292678949899446949,69453588600573953168034982451151365550259178423990249538662354463002510363360399176845243933953993382,568963797815942566069326266817585957886112589375608362535054272131274445307374715018725298286191395842727,45367528243378641100757253180467251433091393047873822970119796098884283241868491706673258898665413936083568995730869429840552,69453588600573953168034982451151365550259178423990249538662354461672308811914508023761087405611920041,8478221264718500142592347195507023307662697278677084001836946109296383376276582077166882807458474,38182514128550852567826667803088516170765339603822968779703539200999669683774924017074055269234597320341588126379,38182514128550852567826667803088516170765339603822968779703539200999669683774924017074049224310351346415750458028,38182514128550852567928533528595157299112354297436501838812305333659121656197536549483908070362246555034632432301,4660951431707867745108959735234627592150733593273981499068363486299962839019094790937304074523164341363124911,94535326080625659639651436392640612177121666363729666338034827406849591597260256703435070535389453125449643751208756477332607319887881284278,4660951431707867745108959735212383750330925544834234983055408559412928955195539176547359556794060927832009399,8478221264718500142604107329570178360129943082532840284984334156743267938751013083203738118761245,75759250501384472466548199069025817964018606912358026234135601341505332662714555112276125025544222813209321646881,204451227295577830261693327023273783556159980436209230106009331994792093057606874315415987048250650381183048828339597669541456680,27436385089943147854186550723484697953442382732697459943948324791767330914995630503749656184507515752967220706450535698508587,4660951431707867745096028784556703634126628369607295993616154687622029990030404857633735785127951617809820462,38182514128550852567932603621961942403685465133983615608925888589733928241519085783077962479469128403850862111537,568963797815901824352542591077503002904881266741393017888028155363401347860263832860828629870960904874802,2562385147830997682058330625170646010876453067525615168410015324775358067434694620040228902192140662030568309923969608499,4660951431707867745096028784556703634126628369607295993616154687488067627820969803331429545302125197438069558,38182514128550852567932598150859847682710942184601812983367785994712281903459169289348831796371239596775711025975,568963797815901824352542576239831986412476953490905444346118072837083024900739323959454407068188657429304,23728945763620733150354675820055576366276520836,69453588600573953168168383082455437883991770976836981078228508856183963610042208395545654734245440391,75759287204082110081238100294868638946938467233386012714039582139540094756721231175933120687612059177845130374026,38182514128550852567928524079028691859844218671272215848376978113783650249859310439315473506800873675771317693323,1719227169111306623257046361918703507990527037142717272988543183195563768217740348594265785754765237327056700078375472630759128411026,2955875760530580547857373827713753632100057172233084179736344092210478738726954792483044659610924528329690109304496945960640613297044,350923655655844257118882007346565786517,69453588600573953168168383081571771707141842473865691457976009737264225509838400594767622128751717274,72151925796941502243122447249411826388642553247159236468951689737714120463661328582275330379120121479464084417435,568963797815901824353635394210570321448494057676874314284217575076929923679183635519507693605643106757538,1677031148742571843706129690780564124740523,11630828274862150602117758651104079448793966079899661020887666522064030039776394073663061364732861067181871812686838496553281393635994623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 52275205317564178025936702931355422898076511221493783247511712865714374211559588774805728221279516472959066749446399351422744408217082753254713000256811969114997827897954084503878299065614628805710094864312791575610729532375533390058308940576417386438069142940718565725031849543634232808611084210162610840397607470517867762289464025936718736603549527813191640272014073769833742489037710814855520876828864391348202067524358220756573725455000523411709063037121801371879172738081738855933176328068681790631481987107037186210816673767848326346358347783592224521353857175923839656922980223646050889166958855208227182443109838395924442534394394227998389425400415411681823537523111596227649368614863254025529137917815410649711360346517098602060801535285095074336755477877428875845321942713858818166883207427462746215924334513150542991882477254166683237148002501764371409803857167619706924443377888126982273334033995428431946233176169626330620080974564879206984547285756536521877554877969882359368321781385824309380177825312689821284868719388368476968188979147593227111675327086217626038376877602711977516013822600920799572768871351590193457029270689834173801895350303804396769648162994599641885982175306165390284517918893028073737789988317624905990382982212410476691360682526652674734594443613096868327322555104136345459548958724408122999536751797848377594604551958899356683657716247369592902982813611496419511794856241172569306233824065314069268613217441068430694864973269456458173499293974099898507122449153674319789754938479953133307626688730583242546242931945790329223851187363231849057320191242550148535278695487690350614533881202232745767544646159968428148312827701460080717846007201230336010311652218232614813271372801701925846277099700502219354149747833048935462110053693776733151947496584581712217644816400505155279590307890976871537801158620165077885861023505445766609451710316704319049395795386497951977736401071875537874967483610500639320566208860884886629794363847073669410261146499537697840072974032155455952231264419081547404022064638983300434003621469683569762659245124342022170381510566346436014508061603281074708323335856048560408662701692641589256303313917582888104803543321890288647112380333313836979658815044805845574927073684090143196091056616522485074476270639468584680872391201442488233843232453319514727062017217458713533911275640919820832808619257956252663502682264221960247355401101054502641462267389721144878375163681746989708995375912021890863404768048264870185581247967828984705511560073602755593080498129606191068490409034026363859914338810762134860597958508028136416810320066200833984857807756132157625188876011963930158176907203294432971972516034928538149629649271873359838940582812210594409925316510015318488156795023364377475123918752252720112670456579567652122903520765125633980059331643702343003547294494365304390956455820076248362262677878527094721137305169652527914113954033587443778174912733892642390792470212021656607389123978502987019579043566394595645348731409836001)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4660951431707867745096028906106909123256651342750125523568035871465701872553614746170947314431213027178163211,69453588600573953168116508226477147218008363474671665256967455073058088233003111330587294849296346126,69453588600573953168116508225593454051592082672581799275257744784134018457920561082867739453129075737,200727545178490135020066913912680295451,1034939119228317685696257170589029049555591204140316249608968689185957652200955250851404950556,38182514128550852567826667803088516170765339603822968779703539200999669683774924017074051642457264590438038350879,204451227295577830261693385258824364351987178309420798349523410161004731327282315044670075063469251689535732840177236621595356259,568963797815901824354181769830174440126125110074571487778314184034376081728734402265153914523429055343717,408833996801721272679962973637140853075385005873223179301272539633159777279166187879903971507874009199304309269965996,8478221264718500142582396091982298476189982324931523709397031556101595997118781263250710415387984,1547507725215742118025555009304405632958984061685411154,14117646546336618962276617950440789,15578693169848101577229818854681953,3046560694211391065443953652066355412483024273953151489560632171139155004419162194760052841545665193718315918206255082857,26936159182021465998391956910681453,29856974723800044120091452048321902,379282492154425413270753587635167726818422957424665856865671963973387199308948053646851106200815396362996126819921263,8807603649199690506409907209168844663729444422628017222202715467001868991697579870440002215113608352759917937,9247955383469784314050033488063132398991320737756834254699938054504097610580777427256712522330382209160162674,379282492154425413270753587635167726818422957424665856866073821111038729940865998084405801151770616306607697705414003,5366550819055098001462942665409929408135013435948433273170411665916659297334918729720622011632238027678765176736815623541,408833996801721272679962867706793081743861299694853964678665149935234437703356612472015044206573584932752195189845366,15253317367491976874778600876721763371642226907898345585215815908823556716599862853235547272490364,5229161496000262736144474484093,3046560694211391065443952784289028995575904554668206425100704014223696187996966754129101961856798390613570433917959384446,25618481175769964207068776516895048439361557917933423414655673253470119360353653812414100975730665501462137602384148568321407,360824677799143133283370828578339066418464010282358908659221690943661955411005223691777912550161685587120373637905387528646667648,5215247115260943201287791151396850475454288218949487232841655079067835674044987643989945147196355496921770887836097162625,826535263452210327648864236512207089992416055295197361171595260236048664189291444836170735329499878108551,568963797815901824352542576239831986412476953892885169666470220922171202570308548605375193624124493770120,826535263452210327648864236519446083313170672403777834884827522268170285201165149502861303410809645411721,568963797815901824352542576239831986601213037617381616952185755705764242827323641409456343293457554582922,568963797815901824352542576239831986601213037215647105887438186820273719742032990778905594847759345757579,69453588600573953168235079324972465835708631600899839816688743168258717859965909095200780130002775436,561516770812749880994642775885586648229149071012854179665334436227510402746941615243323271680397015542570462769950093,561516770812749880994642775885586648214327683590477706651117350146398350541723057206121279483346444789557582176038286,69453588600573953168338829036929155071639405247499558259111453878283410291015538874234038820127485327,69453588600573953168235079324972465835705819361230695692899493249096654190134301332997857960941170065,568963797815901824354546146237403473544841239233050411253160691393512373286080225037053901649621781949843,69453588600573953168338858890571201760785549126763298324736198102019007053476948744843187073730063764,8478221264718500142614058212239010220674156214057024402065474545969292268706975872422633183227285,69453588600573953168294394728304072341742897868519962168120542427907319897729780854487241646978215318,69453588600573953168294394728304072341742897868519962168120542427907319897729780854487241646978215319,568963797815901824355031813460459905812571107120261449059197513467704047225951515132878179104178906967448,676028851321021334838230157279232396840292959707004630282140623147687325947412029889664416854047768908649495936478617,561516770812749880994642775885585919609735243366422887833631520674589447766921580869872280492930500350261937104334235,591068576128544786375659087867181681857285570090636805662086443067927128478407819268301850035163663602759357975080348,72151925796941502243122447249108032402503035774643094027700493715486750563112902041769247136151529954088897850783,4660951431708034627252741521014585514002108783795791594383755613773128175453430379300985593696114861049752992,4660951431707867745115923839125882943258758008895254821219023857699557038276181049664935229942285120175189409,72151925796941502243122447249108225088682593573936013677666190460342423520827282974110946487815405633378394942882,69446368038888408749981274728079219245156862183707116275667784882972204845233127602584933357766344434821917420964,4660951431707867745112939899685192142272261005884445665290155921133616879131026162376038412611115266747772325,312791155741084104200540685598801441638153635337767918264927339977174712788358447782059793121243408820651734341889446,69446368038888409117112199644912550934668176565498720071344036494110392510832885648684521097652786230652632673704,371650791369757827897403438215098340333861843322702054203122606744860358131521702842765995146540632059808197433326010467807767978,32291487871769456527934637291842989,592299588153683067879235775963822267910600913920384173583123244251389895625407793435583577144983553626903783713910191,4660951431707867745096028906106904599796625557718630443713708649421062312711337599279525687536393413332151729,8807603649199690506409906662563455555867249707630790169785894361650653428359397899438316900515863550111100338,591068576128544786375659087866684358732036189116304971017755528170019749407903220704707294905755513139060457267637683,561516770812749880994642775884094678401340468088358335887807949576633708593031158293423283919729131660579268739575220,11539956796951374467730888231395074065865247898194624165789100733929421016685135938957011871045027883206089010463823685539809459469135285,3349168101799700665794256379723396498186203747819456903804100090521207206371487845788252210580981229719181066568833543606,2562385147831089426494216819263589729324056333303901159901305077611373449609676596075917973983741669248157193153340878264,312791155741088584235636074875064722201075248779741250023604025005802131096617112832440607641741393416955079507946937,38182514128550852567826668798827799537718487921137016617600966742750738246680826508869683667262917580118930075066,187579996537341908021010880726303257402606795398220298816928500575258242866537550722686930512019723907977161702207152598707650594323566800319,25618481175769964207068776516961871369022479014843650467935920134767018119074449585707864401565690759840757511275815704309189,11539956796951787647893829700595935422179882072974671376143548948873747583836839726645649383385167638998087342132763603127793189159808460,6261251942448802562522536358586555724100352455938636797076710083194282261042463935938541975956073820048591004477985852819566048959860837744052961542312846011860,21806570415000647069808294366462120316817067705635831360927363294884287128854757950589753461674041071519203782783809199352926991007460826,774433391252513131819386974449476210243919580042715359417719489902705173057818656595158539305317737403635842411080866403265904483003669743250929,1917404205582092758678414424748050990077241502447787241015576368118646578151109075063272326005165379007613116015656601862853713930170902278312240834368641072438850611162621,6261251942448802562522536358586555724100352478102415625990039637859750262599034148932345472471424137176000056302489355095387496299379752890059455010709751049727]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 22242414544564343395852222132590327626484971754790439148365265739124624552359367361739345799210798720159535335624825141752113327056115021280465001321131805679150462741896476271122527226556738003156715632454078858885831118787533503822944144365269049253186886591836996695642777049106586355468527420863344698369690852507900951388613342529441237596991852947031121201493375718538905462299325380124866084543617139905491991491843359356153430445684679914618246602127746430547356214760024631950336422780330960143451805561348163524912528694834363188092697450505087028878308457538141063053013107309863168274827919935150078159842437860770670200413800524968690197053124924042250225495898141395905926568168917007733923594265436361140969884358260904527668172303396646127408021644174950288684889354340521995028711988433959295066442835397916042101862603173644094380338703044847110381130550224575029800208773269078119475430348932473872437850422119042957609213211222682131295926154157958656696956224419044544230820860236350736490626437283779246023646020823869121932546311215696364949948765042836563202731882683781412573760839078959846683038187501816010047136048306049939356189965774142878869279815294683628207976868312515117864872080929203418756525566531522700790609598267326029185610174786100576965455910986157269596041374695304859256462218449079875789964785568105164352825324503173613971796757673071486371923108198247237452303772505381848964638507311486220603346180287735367879726858281274380540394074387678808477137378540588844026179052122714095059518334718203088069452359537906956389615307868066383245767069637641341686590033936855335349518078307114809492731245107178870834959530995265669588433171055905245131575258477047671563360435893017122568237533406530395315811682662510758214151827608582645037639629951961406408946543329788931680359722130423687990675266037551024974378580125072512255187671338595736766099550632906706066262695453533940713252683588680910570179773290311186592537219048367712883154094396440117221417146268445187201874530658185773003428013667109120524049152706524624486003896183807588133080390408086733827911767355671878160105800111611185901766218736309775825208368474640455034667843361354441284718674055276119681831741410759069443602672241633904837175174099188139475700146079748217516502182803940435189148643878758272335775214774084229883703374580929241164821155064300031043889680648532191694553753158516127317519989765802423183089072998257238348945069696298423029795366148763727524188613900639375593075154190272934571529793513385798622614153353615636794954268360283696113167665407172486695394362129485982344900383704162857984382660037374474377481114068068870794112266263882817389393038149443974785241927596631677321840978114375118732600832557016589460331378982666321520832455253981491608488968880080559799226143605598897654880591712196097401008371335894087508647945845253664940322649994144501154869249603366773975415547963563003620560413895164519579810421158495118669201890561344552969749286637395824229040883858077517913405209871066697279872798777131071379421071208259375447171820162665274338412009255680063820403719134358161436379238196475972589132435634262078685735682064)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [98210010381565568280840927316881158917406488813405689786805757203505083193644038638539689654598526665092818974694636749023567073482407470338219301777022,2528899519904839966203486802522566282777666228376255307758165278518364086041696655859645199873804317934861505707517852624365729984340,6752628889272586432006609258345588309151552571435435723633993198019240013478260569692789918598709180580867926,4697654129345482357603314404014065355320343899579590074630764734585244592432061659463983002944747185627049815,6752628889272586432006609258345583785691688531274402531727579598670405373586761081923227128290658801716146131,312791155741088584235969847293361757186283413211522616692169337013740084058147829086088095819471881361488273115033595,75759287204082110081160689445837162479433586023050286888595313997506072054018351324453173259781496767118244425726,20991059131031533011444244390144357060267458867163074737327473416221425661176216104873752266560255312878944258708828357505023]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 601748217394670159196114750614453750655801004187903858511111185804780063018682674982295870791714349541368588633718821074535035370939818554182602139427157999758155495942200570578008226923436192205615355563832310267041378811323788781725907823422530473153671861717742625118691791005709559500631482352667469301259734675962504772470776179058820276812976645177637183924412308943140048640289126891726480282905721180380069967345031693749754765122163544844062768490767704492754895011068681152697451261820353383032513694442392673301156642599697406026883338311033435033996088357978987943257667306657279054130795908298954531109070496811286957622240815102025032724913402634185783902329061959604297797496162004310283868821638357122050150841832480012587266837420498418383722143152605026849410019670941725958344199027258701461407390897478154607290377437618705554228910178343318263152123928962544288655044263669900696280683694989268728521373459394718733424302646373051678074677730651319578661271699972146268143678784070659768058642074312343709295659464206648001640932177333045129118311235825255502148634967181021090152256855161089872215274083606255032835397535133886405266415723814246153605467980417900145995847193396755847279879481817095719122971938144569813774962858786412340426945284811055803353172358116147287567804983776850307287058703991969291057769614979621151099694180825322992800633349757265141378413108429836132441264814449964117711289841851274931041397759234027947773069023974707415389760540523968641467899729727875840173027885390593459258282807410603364767922363016309801477288392600774808298014302371767311587941402983171940363385322211752906876039381860158449425559973483028763076161691900331717471780165533483804702948982100263904048801939750958218097074250998718670109699816846417155043366676855537911968326708633341673360194464152173260738001030290148975006232442735694132638468936615863718815621872066864718772542896404961392831647714901322206003779663432596383376631203244649950151548673300354127715358817917639349749955418693641490742925677580986919106926038402100265034863418510347977274241757082128790212254271684519416096050513521363094223575884793658129600180903307676285215937696191621735469474938360565587331849128423795935342216152682738249604331024772185046459063802409292265619774763901694912587265160737592038182121823587486632061323564257063223946697351680666185972487816477396005185894800248062717679692972752997726956798958086543367475594800563756040745244239143236734959168273197457847869592884711459952845078653249190713624712788095099317215546092613779380860054986221665794113882880136914560652348610314203560075712639552587488511616443198196326014590527882083218081385996188242586625166225448368790539239747659635944554845477022956899761396803065912411032444)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126335341702677311637735297065139758213020860442489344676290748619332885450359980198834527]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 352 s16 12288 (Replay.Compact.unpack 352 12288 42439834469991221940679028562097796579493577110911232646766078455850951347723876253001517844776116293119599652190444479071412781895870979744210465451371363458997305223493819191524018483469237967300209375469108735720048344673553122793549769950034274183714912653151181472779605123303834012035452429333937197203190959799716604648532858058865971884319817475082708976035616274717110985851910283067942627405863504143715962776137546988685248496966414308434265320284177595254868269287273687409306209743693109556603937954929931605219510170158624843685808310315318832718865071629069210630641682750036798412172695905507697205522215942012482765535600724149901357867727865255286500456423618537264915899681552038614760462569387921413658148180243144046087935954222316755690868626762145181977548603519836328791730292293420938840955883519245511906188893230690792429439430495757801629649239345975401241701426724892218022442288912740561469075669511690892289875068385546450182788687111557820182891101178750528835879240114816386291956256578883814231994746693637438683255865445976685076022947114711543249352412365557583084477211720532698530243132932819813970538742330941663213075074644123385535624238307215877326322695786647087529528192376207868969273999195492777086556459351329960079030551952404859851459368444059583819209244505443689353536559871793228521011635973987472226910449512997694977287447389259493678863851361340470431487162620497569977579598231430267292350568725654255445658940449226443818025933034306687454085034249050630792250503106430184978380210812482243064177770907296335579740455036000130328623246068194991056616676470083681608487437201895624996804577692283976931172715817400322083612702438359115786011844659159687223728925667484859870066563387011325625208051671280793912585713930365873968714037601501921611518231749802293550194619439206885593255672985277383049664683618045070865927532108883451036724551067628310098085665759206507341996529152327792130890372683267525911493791754710606042214716980112572397)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411138527755580256724062760199736371357220327285620365066248 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12639
  rw [show get s17 12639 = 33471151064761179411138527755580256724062760199736371357220327285620365066248 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411138527755580256724062760199736371357220327285620365066248)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b54 : f 54 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411138527755580256724062760199736371357220327285620365066248 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411138527755580256724062760199736371357220327285620365066248 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b54 : total t p u 54 = false := by
    have eq : total t p u 54 = true ↔ (∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 53 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 53 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b38 b49 b54 b56 b61 b63 b65 b76 b77 b86 b91 b112 b113 b124 b125 b127
