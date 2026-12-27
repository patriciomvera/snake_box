import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4276487) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 44535120011273)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 4260111) (leaf 44531361898509)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 64327134912533) (leaf 47830433718279)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 48930482233365)) (.fork (leaf 84114854322185) (leaf 35737953378329))) (.fork (.fork (leaf 85218258296859) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 18144022454287))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 35736342732825)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 35736342700049) (leaf 713101823203226734181224775704))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4210983))) (.fork (.fork (leaf 4358439) (leaf 31338833174565)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 25841409253391)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32439284441139) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 35738356228151) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 70926620696633)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 70927023349823) (leaf 70922862583841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734143692805)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4211015))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 57729796874309)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4391243) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 44535523123217) (.fork (leaf 53331750363153) (leaf 831958574674898568059919368208)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (.fork (leaf 66526426767385) (leaf 69825364418639)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 69826438094895)) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4325749) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 4268551) (leaf 70927023825007)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 74225961426947) (.fork (leaf 80823031193603) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 84122371432581)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 114908697059345) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 4473237) (leaf 118207768879239)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4538775)) (.fork (leaf 101715094462613) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 136903761797273)) (.fork (leaf 4473241) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 121506840682651)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954585)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 1039938548413022026771641434148)) (.fork (leaf 4424101) (.fork (leaf 1054795642494563965795006758954) (leaf 4440491))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4571565)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 106115288703129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184537))) (.fork (.fork (leaf 105016045559963) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 139100906021037))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288916514748262704857150) (.fork (leaf 4407743) (leaf 1109271653573446052925511303232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 4424133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4538821) (leaf 132506789224649))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 131406606491791)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 4473301)) (.fork (leaf 135804653068439) (.fork (leaf 123710025179351) (leaf 136905775325399)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136904298930329))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 141304224555229) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 141302345490593)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 131407277777123)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 135805726941411)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 4456943) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 4522487))))) (.fork (.fork (.fork (leaf 4555255) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 136904835801273))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1302559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 96216998600721))) (.fork (.fork (leaf 137998441078801) (leaf 137998977949721)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 12080734260)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 136349106503696) (leaf 138548129792016)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1597587)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 11678277678))) (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16643981379)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263388508236)))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 136353267253326)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 138552693194836) (leaf 138552827412566))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3580043) (leaf 3678219)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3940491))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22482649104)) (.fork (leaf 25301221392) (leaf 28925100048))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 21 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 18322145326)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 25301516340) (.fork (leaf 26912129076) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 34159886388))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20335558720)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 25301614656) (leaf 26912227392))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 34159984704))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (leaf 3088451))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322391116)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 21543616588) (leaf 22483140684))) (.fork (.fork (leaf 25301712972) (leaf 25704366156)) (.fork (leaf 26912325708) (.fork (leaf 28925591628) (leaf 30133551180))))) (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 25301729358)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 30938873934))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30938939478)) (.fork (leaf 34160164950) (leaf 18322751608))) (.fork (.fork (leaf 19933364344) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 26912686200))))) (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 25302106236))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 30133944444) (.fork (leaf 30939250812) (leaf 32281428092))))) (.fork (.fork (.fork (leaf 33355169916) (leaf 33892040828)) (.fork (leaf 46574649350) (.fork (leaf 7586487) (leaf 46708883464)))) (.fork (.fork (leaf 64700539577) (leaf 46843117578)) (.fork (leaf 67250987707) (.fork (leaf 46977351692) (leaf 69801435837)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩,⟨(missingC h 2 (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),(missingC h 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide)),(missingC h 4 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide)),⟨(missingC h 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8815633) (leaf 9110581)) (.fork (leaf 47380054034) (leaf 77184312003))) (.fork (.fork (leaf 9716863) (leaf 10011811)) (.fork (leaf 10306759) (.fork (leaf 10601707) (leaf 10896655))))) (.fork (.fork (.fork (leaf 48185458718) (leaf 91815830223)) (.fork (leaf 11502937) (leaf 48453926946))) (.fork (.fork (leaf 96782492371) (leaf 48588161060)) (.fork (leaf 99332940501) (.fork (leaf 12420553) (leaf 12715501)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide))⟩,⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(missingC h 17 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 13321783) (leaf 13616731))) (.fork (.fork (leaf 13911679) (leaf 14206627)) (.fork (leaf 14501575) (.fork (leaf 14796523) (leaf 15091471))))) (.fork (.fork (.fork (leaf 50064736314) (leaf 126179762923)) (.fork (leaf 50198970428) (leaf 128730211053))) (.fork (.fork (leaf 16009087) (leaf 50467438656)) (.fork (leaf 133696873201) (.fork (leaf 50601672770) (leaf 136247321331)))))) :=
  ⟨⟨⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩,⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide)),(missingC h 31 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16926703) (leaf 17221651)) (.fork (leaf 17516599) (leaf 17811547))) (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (.fork (leaf 18991339) (leaf 19286287))))) (.fork (.fork (.fork (leaf 19581235) (leaf 52078248024)) (.fork (leaf 162959909641) (leaf 52212482138))) (.fork (.fork (leaf 165510357771) (leaf 20498851)) (.fork (leaf 20793799) (.fork (leaf 21088747) (leaf 21383695)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),(missingC h 43 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide)),(missingC h 44 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 22874821)) (.fork (leaf 53554823278) (.fork (leaf 189940966175) (leaf 23481103))))) (.fork (.fork (.fork (leaf 53823291506) (leaf 194907628323)) (.fork (leaf 24087385) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩,⟨(missingC h 54 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4276487) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 44535120011273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 4260111) (leaf 44531361898509)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551)))))) (.fork (.fork (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 64327134912533) (leaf 47830433718279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 48930482233365)) (.fork (leaf 84114854322185) (leaf 35737953378329))) (.fork (.fork (leaf 85218258296859) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 18144022454287))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 35736342700049) (leaf 713101823203226734181224775704))) (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4210983))) (.fork (.fork (leaf 4358439) (leaf 31338833174565)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 25841409253391))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 32439284441139) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 35738356228151) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 70926620696633)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 70927023349823) (leaf 70922862583841)))))) (.fork (.fork (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734143692805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4211015))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 57729796874309)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4391243) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 44535523123217) (.fork (leaf 53331750363153) (leaf 831958574674898568059919368208))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (.fork (leaf 66526426767385) (leaf 69825364418639)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 69826438094895)) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4325749) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 4268551) (leaf 70927023825007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 74225961426947) (.fork (leaf 80823031193603) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 84122371432581)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 114908697059345) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 4473237) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4538775)) (.fork (leaf 101715094462613) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 136903761797273)) (.fork (leaf 4473241) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954585)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 1039938548413022026771641434148)) (.fork (leaf 4424101) (.fork (leaf 1054795642494563965795006758954) (leaf 4440491))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4571565)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 106114751783085) (leaf 97318524526737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184537))) (.fork (.fork (leaf 105016045559963) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 139100906021037))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288916514748262704857150) (.fork (leaf 4407743) (leaf 1109271653573446052925511303232)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4538821) (leaf 132506789224649))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 131406606491791)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 4473301)) (.fork (leaf 135804653068439) (.fork (leaf 123710025179351) (leaf 136905775325399)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136904298930329))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 141304224555229) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 141302345490593)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 135805726941411)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 4456943) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4456951) (leaf 4522487))))) (.fork (.fork (.fork (leaf 4555255) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 136904835801273))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 96216998600721))) (.fork (.fork (leaf 137998441078801) (leaf 137998977949721)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 136349106503696) (leaf 138548129792016)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1597587)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 16644202616)) (.fork (leaf 16912638076) (leaf 11678277678))) (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 16644333688) (leaf 16912449571))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16643981379)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263388508236)))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 136353267253326)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 138552693194836) (leaf 138552827412566))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3580043) (leaf 3678219)))))) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3940491))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22482649104)) (.fork (leaf 25301221392) (leaf 28925100048))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))))) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 18322145326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862))))) (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 20335460404))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 25301516340) (.fork (leaf 26912129076) (leaf 30133354548)))))) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 34159886388))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20335558720))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 25301614656) (leaf 26912227392))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 34159984704))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))) (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (leaf 3088451))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322391116))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 21543616588) (leaf 22483140684))) (.fork (.fork (leaf 25301712972) (leaf 25704366156)) (.fork (leaf 26912325708) (.fork (leaf 28925591628) (leaf 30133551180))))) (.fork (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 25301729358)))))) (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 30133567566) (leaf 30938873934))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30938939478)) (.fork (leaf 34160164950) (leaf 18322751608))) (.fork (.fork (leaf 19933364344) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 26912686200))))) (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484)))))) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 25302106236))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 30133944444) (.fork (leaf 30939250812) (leaf 32281428092))))) (.fork (.fork (.fork (leaf 33355169916) (leaf 33892040828)) (.fork (leaf 46574649350) (.fork (leaf 7586487) (leaf 46708883464)))) (.fork (.fork (leaf 64700539577) (leaf 46843117578)) (.fork (leaf 67250987707) (.fork (leaf 46977351692) (leaf 69801435837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8815633) (leaf 9110581)) (.fork (leaf 47380054034) (leaf 77184312003))) (.fork (.fork (leaf 9716863) (leaf 10011811)) (.fork (leaf 10306759) (.fork (leaf 10601707) (leaf 10896655))))) (.fork (.fork (.fork (leaf 48185458718) (leaf 91815830223)) (.fork (leaf 11502937) (leaf 48453926946))) (.fork (.fork (leaf 96782492371) (leaf 48588161060)) (.fork (leaf 99332940501) (.fork (leaf 12420553) (leaf 12715501)))))) (.fork (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 13321783) (leaf 13616731))) (.fork (.fork (leaf 13911679) (leaf 14206627)) (.fork (leaf 14501575) (.fork (leaf 14796523) (leaf 15091471))))) (.fork (.fork (.fork (leaf 50064736314) (leaf 126179762923)) (.fork (leaf 50198970428) (leaf 128730211053))) (.fork (.fork (leaf 16009087) (leaf 50467438656)) (.fork (leaf 133696873201) (.fork (leaf 50601672770) (leaf 136247321331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16926703) (leaf 17221651)) (.fork (leaf 17516599) (leaf 17811547))) (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (.fork (leaf 18991339) (leaf 19286287))))) (.fork (.fork (.fork (leaf 19581235) (leaf 52078248024)) (.fork (leaf 162959909641) (leaf 52212482138))) (.fork (.fork (leaf 165510357771) (leaf 20498851)) (.fork (leaf 20793799) (.fork (leaf 21088747) (leaf 21383695)))))) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 22874821)) (.fork (leaf 53554823278) (.fork (leaf 189940966175) (leaf 23481103))))) (.fork (.fork (.fork (leaf 53823291506) (leaf 194907628323)) (.fork (leaf 24087385) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348552,149555675439302476629079998582422769680,36348583872420101510567642270797843,337644682622688423273183280481670402068,337644439144631823594504201035474407446,170161711646017024453073155569078505496,36348583872420101510567642270568473,200727545178449032575217684647669960732,43974660955555465882030788471492651,769630769196,38944762041267400733681391961641011,42512821916204311943080085215842356,180786690887057399296261342489443831862,170160738001215899141187540654882164793,4536095224758256227553485590586,32886730854116157514563312765433374896712696565822,36348583891762914624401709066096705,329669314529127012267222960764056244290,40161567950068951842328705229721669,334986226631124635566015799560618381382,2177945403340812686520137377560824216293447,1644360053834124851059899494347431228936265,38944762046103104174287087970193492,43567269502090665129625028923592790,28485177951596327080023,196739373710084838569004015051107209308,4753999269073820604872522731613,3169205089899514502266808701026,139864739939,334986226631124635566015735788138664036,140940972133,145237708902,297766625527204496884829708158133866599,337644439194149424428049649083057311850,41216362200273177183272971102195821,337644682622678749505226878858565652591,147387617392,129667010674,146314006643,139865002100,136650199158,212692057483959033993285391561339703415,133428187257,129667797115,146311647356,334985983202574757716887362800646361213,37930847710032401535105,212692057929625910616795628322530791555,6154882267793533346930356730734165266135311712500276596870,2206991148294064896001969964121238533673771585601999573128,39674790119581311752153971198857396,212692057483959033993285395959386706216,168166896007538530054252413313636372777,49820989348360737932719116099177537114424334422416686878855467,3169281252668872079474821173548,1644360053834124851057981014944967000494383,196739374185455023761037313553412002098,24016036828635119678110564402598196,48414526216830416948042646119690897058842819411598665361690933,20528264717921630841987060077302075,396611797910050327778441709481646535849188649449003426562254868831,48414526112068152707116861314203013643698757208886850765492584,2177964678688214697677821434983189379027305,265862476172014914599720371987679809944,26616167206741051680038866813531327870377246282944186137030839155743265198,1897355629705946168515149896779279130905889559163404879984427723437431457195495862,43162096766047774152942870219264439,125837411219201628809186880291811662307783933134305507243713047965700872652800917705429492,3249043848881087529461154118035879806773105846524809977316021914833402,17525913464381783376864295151997439]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 482470077873390178537277377020153441908036883452851012394607123729573747774664458647715438546080460326519222749810823774101673859284117796575210061451575965306267644583605875891252138898187302082304420491038368632785735640074674355726918151393047696783830919940444359453712934850799320253953933651152798820179921056263704718530090767702020751237485607087270559105340561641439429222225466728351746245232948877855983165965911745955361678818841059097801575272567928881327708662381070489678631491985693635184563837451215514012461919795869578516174978628299291751918369521669532294467617798917394819244759372012817149914400083858489124924549194904526481090312019345471580498393608381545398007677631257016373875897220902963513482620820075686509972262604640478450799014940365706053024150624683983992697349949879014557051289319619813835708179786114734528165494359706104275611556358662559005473317360266345918516573445726347205773978495266282150996025025277017924112085476342360560153770403259842740807544894345272176804642731253389706746273499758036490921754311960850181986781718261337570288795058779556747507742750678612278898745574488620288646386386047884219628170272392652536817033639498211234157977663647147943465706011501386605751091833418950349939523950274907107073444047566477105433564576674637362809945126476484790303041577689113141892994340183463029624698324900557938534621395929693242098931432256644013394609817173589556331820187312647460970674060567165794241333344648042100869836330282239028343231372762042640991004606534749231996316493882747377376714514969063431172023695370237282626145651826662076495406830576589875881140715243761548683508554738615118989371985280550187878425070080168770861905681936962223924803269912401587890508032107802392095589747176219862519485362801906571680751259387144538457334425772346302928957311216207163250370745296369994073609128649536860947373256327383363068658908538523804451978697859494875330498393972650530034313586922938761152581908780807218991554919085456927889267447899634607566384700729870211969890186173797096276658314028818572019111105153622508290232950569534901214085123760498985299853839909971734134984948549550671400191508337051568080789573275789180776330403119647284400820438560795689456948062588818921228001410246669223657488357973618796771540492069584910821712696853419628882148271305989736310215598963382449318741727747064819866716465828292783076057259920107415541854464702459029777853332861442317768264452159099004833076336006657035536943255287118020389637475477927778389286414827216680555233364274048268333933645729365602324562703687127553342737326003069104731793776856080604188782193620983676206271032923056829428561712966869014798255940685271043460210958147579427435870784601072511377482049043569900181994274397335855522554431882171005917634113515019573525230694317369655595774840083853749455182155224157845631645009540204024797011479327439905450362989403422250961053454559605147858103975620158443319567354905393480118903388338169499869338747757403607616575297049506395273927859552997570016766252005998603445299410997725315296166855851214052274442470345091456045054)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24989711368122979023220606944547350,751328401830199965595201289394025873053751355124290109,43242750948432238402841872903017023,337644439144637868223602263186231661172,3723878398533908730527130325628,4753999269073712500876392764029,32454242362093741088905258800255623,2911758290802637286683556647560,25962752089563983969351706162401931,66172378704315485501409238568215357872721621060128133244468194526125898244023371399978243612490175118,40242836246231324739646833957540495,148459852432,4437082994599965164110731022993,36348465030176330186136438178845331,289791500822561956476607493682885169812,2341300881777161219535163002771723456516757,337644439194159096572332202881644892823,25962752089563983807211123655053977,1481023850744702943302068360190755915174554,7405832655303098032860190200639126858159774909499028279963,4952060006904763897976056320668,3961659608259324773984574608031,329669314529129430118844100839923421859,329669314529127012267078770800868201124,44542568424457712653901311507501734,41945152189828673927506035142103722,17841908446492996245775707139115049466559206063,311559842919046692059765990954666155247404367073611223720190001185991761914232798998578446952601419428944656814150322,3268289863133308068728265839283,218009618434841479800169116966624727733,273045089196498476212436673707951089350850871925768842751822691414618044631075308515201719,305741587804222453912633502745214980793,4476666848432088471460024292030,148460835519,41216362196644038415060470910030528,1644360053834124834132871930343378427253441,110356576607101797108096338200095887757124739273412,24015571422417713554258430401974983,1481004570367263352856031381048371540398793,180786690877146625427060612515202601678,25962752089563983933327306921513680,25962752096817538833002882751959769,298534343392,347394380514,455856722663,484851290856,564317885164,583647597293,612642165486,631971877615,700698563314,720029455091,42837340469862738669863241236419324,43486615319706200879726026239841022,274537058905727838789227352325052976796169956398151449518732044329100340366183167133061891,45110475893359959425771834543510279,45434994447018386152554990564086536,6225499801588489,50986810552840819466,142263740549316615541515,49653582334344368908,138791064333,138792375054,138790802191,138791850768,138792112913,41944676733798531495709248820712210,41944914447302065171209562179834643,139865527061,42269195287456958222492404841288470,145236661015,145238233881,145238627098,145239282459,269066503305220183075193615722776522630047222719390061012298979599472768654975041510937372,269066503305220185725518147595437947555064938739380624626886940583275585899045300002198301,146312368927,146312434464,44218049870799285927118155486925601,44217970584600067152969673089553186,1257425263785782639191200548,43744138338774029093,45077366556733543206,140938351400,140939399977,42593713841115384949275560861864746,142011306795,142012093228,142013141805,42918232394773811676058716882441006,143087145775,143086883632,143085048625,143085572915,43242988661935772078342186262139700,144158790453,144159576886,144160363319,147384472376,147385389881,147386438458,147385914171,147387487036,147384341309,147387093822,148457952063,148461097792,148459656001,148459918146,275034382142137622781058202700538372711252696528958233621584547322190682619125442017334083,44867086978116139380684467528078148,149531693893,149534315334,149531890504,149533397833,150607008586,150605435723,279012968033415915918301260685712939432056345735337015361108259137335958595225709021598541,279012968033415918568625792558374364357074061755327578975696220121138775839295967512859470,1073008986387498667707211194804082915511888346186948020719381479625743338148687,27313001374957048656,42269848960903835281478738002482002,43243404621879115461828206064210771,42594387324021037397513925176824660,42269611266746657269405941041075029,43163225779453746131677400647471958,45191149885203199064922868645237591,43893333193531506056603218662593368,19148456740462739700920832449975129,44217990394058842542234905365320538,45516064608692549449367529447625563,24646544938501083996,25979773156997534557,29294747940331787102,33871042882779812703,35204271100739326816,2454407924390225583064224609,25963197756440607443559670334100322,200933219917079415087609207123085903902713270970482688735674117751747401391686538666021731,24649397752673216380954082421280841329770846317497700336173652356153398029527600436068,37159692081219635016118158491751269,2931508511770125558515583161190,32291636424574613711617968346076007,3169281252668908119266956415848,3169281252668872081673844429673,2852329912262680086762054226794,2852329916837526664636671988587,4437086614293784211702045217644,4437086614293820249297304687469,4417277155666058993050819433326,3723878398533908730527935632239,3723878398533872701730916668272,3723878398533908756916214698865,3723869935610413541557664486258,3723878398533908756920510714739,216680227991626147812073671582868935541,4753999269073784576075503768439,3307908780684068547398021354360,3307908778618033211142551573369,3307908780684086572792720855930,4991683760158784831759117456251,4991683760158820860556136420220,3723878398533908756920509666173,2931567749578026538715247285118,2931509719957967308410813944703,3248480404358026903089242706816,3248480404358026903088705835905,3327718239459457803828832244610,4991683760158820886948710454148,4991683760158820886944415486853,215350837716757361802056450171237143430,4753999269073820613670764811143,4753999269073820613670763238280,4753999269073820613668615754633,4892646137688395506226247963530,4971874301383395579727426818955,4734189810298395324043813131148,4833217761362263787724288037773,3684259480983130226464554357646,4437086614293820240499064181647,4437086614293820249297305211792,4437086614293820249295157203857,3169281252668908119269104423826,2931567749577900431328611144596,2931567749578026538715785073557,2931567749578026538715784156054,2931567748397308810611199841175,3248480404358026903089244672920,3248461060364195340917863093145,3248480403177309174984658391962,3248480404357900795702069695387,24014927634359034497631122274653084,3307929330356966659838521578397,2931530272877618485211369182110,24015403004544226530929624579445663,4753981135186490356633856152480,4753981135186526394226968138657,40891843652658051479112226904380322,40891873368057206489992163032306595,40891873368057206489992155247580068,25962752096817538851015082238055333,8044255183450921181592135618427878151613865746155832912520914945491397965216551234443207982027686,65898505079874915915668342101513258662611025006032543045729175270682150071154702344103085686627865511,30506011848043777960030395153748905,380174945595684516549026326257481155495175885068276652,354244615838900883189965544579389297584,2896650335649181557428597256690425469670321,3307948677597569300769808782258,38944771949623418457329287430149043,24015403025096113002293316307948469,108163253709872121097190598311940256327146248868792,7239232804119049745371730425634590856876680098575943128531986326590401,30506011840787713996911619969029058,305740289611161948329642283204863235012,305740289611161949215212099532488086470,3479275619725248328983523385117586881175983048,38944762012251852933385782236812233,329669314529127008725412001644814013386,38944762046103104066194100110496716,212690516020836410021178806148493480909,212690516020761455292052988652118086606,337644439134734347909319220987038667727,26611719851690145441419647567270864,1341079759840499971006083916684386130050996685400183761,311559842919046693153458107016111670152206131334271118280517138736727822643005712436947000315092890099055392345658323,18290419860119582576849081159304356496838019228743173155612967032829877306470320182975468578902996,3961659608259324773984574411733,2232717268081018566577926120860675479198253774705520331054004360957787012938112943833999315927,110356576607101798487359663146507944383646524543963,110356576607101797108096341828201692331500465591260,253903155390880393487528392235268412381,38944762046103104012139907586724830,2880193821469335973430541766318724724397023,37240900967143111301280301044536288,38944762046106646003185838929744865,24015403015424558907461287151801314,265862475865002155865607695309296112611,24015403003335005581424214561461221,116933333969600480352114218839570596634801348809704,24015403003335005581428613681812457,337644682622694467902191211262225814507,305742967057593103798700479629672977390,37159860451945310204367207345001456,274537058905727839120767303048164372060619225630470179667319464873083935100779933267497970,25962752021863400093087530986476531,32453905642403350847595833979311092,24014927625896553688260121381278709,4991680133381362016668612301815,27748455804794756830026510030836729,180786690887019922300633359198328099835,24014927634359181999515117696553981,41216362206313673940457628393935871]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 560548539918698248124692509491549591956693548450417738196665908974255250854536974929356350532358013665991138198161807642091192133077115885262192576110925806988312646895077692528310597247150830837718516415446016458532661678598033141554822412366401016274233460468957230531198050845363095618571446412312331785829449594763029107180100331365631147402898078117796914436415765687006047760799516805712250699943594610424856793876175919402198670127030317423728453064315991061953291629094514343251507342456795564477392247083455184864758054645022602695856005267135197080520480430745444995779370581397848082787571995480706357278308290996684235238664724161932677263760585729019430716200392983986819881561614577562685087378632113501833231807526250651968355544711321763885208115045968979862706779777763586361233261051157255602220986499775829219083255946184826628455447898481951904362231385420782870854049363276724184537133252130784025645860079747466304181592742063250443660687281988822757689520267810220195048559261332078288178559394393431164020583669921574820678499210520660326439361755614162301943177857853096911079443787228247455909893017476771022272685330628979493573584171779016598277996070836329576006360825347101680163472250626804357466788445314743178283120757549417285801638298716219683746857495553476534619288475778805841930590350254973617530555452910009335633826353559505071050997387654019413339696963481598892229086242411210007204189558429560505049877344365757938515877872030004731110289017673791764231013228965507301408295643485339935723385488690591778851017719206695424765254492743574678665082784169727192269236712423771299690613111897069231582126243253709083125330610402493667766824712810939388565073707549631030034804513142960667491268268088181536492373269223418630305463860657837732009312214340600522579322430879682723722732859545921503848099415853433511612392207626928766574736105074473861702686453754563227741522575997871649795252272869880078681072157179949960665449071770404924698660246596593468591896544276792374782923775023416135749841799907194054896515532830756577303266603359927413997803838182741372085931563093612988122204563676774015188902273778128857039613053469960880117670062749503670878077131050818527250534992563521656531379140244978323997572745617460669449687380271226086253397661139168171580064546638672395933972393467058383785848023239111061616575816092171172551165276663540102871226806754567589776655034065305942172310303220777060655722425271741120756627931937191556862611952065245582367130325440150004909597205582654108345866016985182405472802900248175506865603987304889986468511504143479976453983524072304208800135455917169675639886586643806317244989087915552741227407581105837125184243432964669807653954280446398483144616727700163646961651744537316396678686135542868739077029981336312056585444434353559226692258196180361680119348801720590155115284263670029987111587812294231177346838389959508031824558601404717251673931209630693046974986441976539745994546631082652257522040336223700252532966609003329393065607333209871898897255907574344558135734119228169270046660154009899423035077106331574936786723716013107391558091480990369233752170674120093708593309109377945240674153911872233506177340329458793094263962902067190525722933926574635507638204984795253061582831330985233749576508836691510186293592448138564820969465932907080912594923168418288786044921221257012337315278980401546387087792390148195306275672416655986811918215471718971635859073557343444697684693443590151450439913915029868479994170623921071596738730675130530227769977220129162255687172290424619605375571478454944748056695804294492596181341085898864479551553490365776480904379554808039999718296474813795568865991700879919055370702427993674577231924794273587408591452889387039608785437177685785490652426205816133882033318537477293450197434899418226212681878678934987573368535140642687681592991131234699028914644476365567550401695702631524615732847934135557845003316681279058618890526270999090542034028477428794111203025512793378550783001263143256302214077222188565554293108771905168181079005704422330353942633519464589111495102022089193245712860372)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1644360053834124851057981014944960557257728,40891873368057206490011954241606657,3666789717468756055520180534594975302442822852179804280407148453794822,353595011675925481313622101479824364551,2931567749430452586125570872329,196739779833653141571135832632496231435,36348613616830967308897256181634062,36348613616830967416983647238525968,24015571422418008684149211246236689,24502874186631445776217964878697490,2901980534962489597410538748409165874566164,337644682622678750243096641806947718165,337644682622688421649509459045432300567,212690516020836418285482280756957942808,329669314529129426429441249515931178010,1742442458414731581779862038066639269794848,108163253709872121097190618865302575331717933470753,2931567749430542671314674816034,2931530272730134617810258924581,2765985240045063563448456260643141984326694,37321971167507623768638601145193512,40242836246231619401088478442165290,2931567750906282192812317611051,265862475864986437616253205729169937453,13471261792859106092296916727057369904702592046,24015403015424558925480083706876976,36348613611995263976402144514282546,3248480403915305045320213468212,1742442458415276322546730454003616658527289,329669314529122175530854708355058373691,348928272010818129802198241841128772669,38944762012251852897356984680977470,25962128096456232452716146101064768,200727545178486508242608070025156170821,329669314529127008725411999445253887046,25962742118343085792008941171905609,329669314647975300667699457731209991247,329669071219445975590522201567422583888,110356576607101798487468609130603525259917163533393,11330096293040006539402480719477573655202960466,3114393154319847559569623827010099400595163079416817488980,1595459959802725429652189596414422045134519129371415638,3248480404358008888690196354136,88431287059663199562113333663126607758584455468121,4437086614293658086717048525924,265862476172014912385984982352971142246,19148842992262549350840910433326184,1030085803425866628615685379179,11683460271360928952060639893886062,24015403025094932410672598896252016,269076216753432836351844045205503374656644468628080059729579634871200306332853370357912689,138253991962742876746046859520825103475,273045089196498476212436673707951089350853429732067356009528208072438114276141139901912181,10147667562902037061753778238769628186041656058922338769667538425780016781217684185269033280536843275546498167,269066503305220183075193615722776522630049780525688574270004496257292838300040872897647737,19148843016445345784024781799429244,86177518717,354245183993966258135752028319805183103,26449272401930184010181749831210112,275034382142137622781058202700538372711255254335256746879290063980010752264191273404044418,289791500574969112473386972039515608195,289791500574969112473386983034631885956,3683332814323746723239970159574006286458635621510349699488038363200387126044759175,1742442458415038590909604812374814252602505,329669314608361218967827416766899295371,2765985240045132897769147393483157471630476,25962128096455789640779783964759182,285803329829580036330057194135986017424,40891873363220765341772897511543953,36348583901434321181318742463747219,25962752096817538851017280993006741,212686865177196978851373818865549481110,200727545634048443732645679314963469464,1644359384108484352579628945579579699303577,36348613544293647100473241506714778,30506011840789780536655439535543451,24015403000916416018380011912565916,3169205089899388377286107468958,904032306555553959085484315401121974477038676600951970,3723877189608053087101741962404,24016086405474498940258565040116902,372203474579310141894088338353777874088,2700651024622628291533423876722973665039529,24015403015424706445376282910921898,2700651024622568841397317967286723029669037,25962752021862366931282223063635121,212690516020836410021160769758677701810,265862475865004573717246933364547753140,3723878398533908730527935534262,24014927625896258540359344638301368,24015095995414188626730668753360058,25962742186043669632272908510729403,353584951561122601090581810463697343677,25963197680277837977869680838186175,30505942512518736502702754286441666,350936555684355638941192705867319153861,13470597561009150779882697690729843553583011014,337644682622688419878622027969315345609,24014927634359919941346655232824523,180789044280397931634582743388680099021,24502874167286566609022247913329871,24014917721167018437698118224188624,37321971167507476194809173950993618,2504641069548526305335372002714241869419732,4437082995780556760633517315286,11280538133259982205459231384879482356524236259778277807319,212690516010925636152086164764332397784,3307908780684068547398826661082,351586159847331051444157930458828608732,30505942510100884899502292956058847,4642603440866570056375354393641124638271258933838084201004290574042225299322142377133429850023576900426896608,305742966938749651101484358611524523235,212686864563100137711684613937781183716,354245183993957793293813470082250151142,359053624936848659371365609,455767690506018993347859693,2703702151933648721566110946542,40242836246227044608562604036068591,3238691191652452513065594814267165657495381294326095903210574185774092707201914098,162184233775764140360870569237741704436,25962752021862366931282220647486710,30506011840789780320504644432991479,24014917728420573355390289171453178,2931567749135250637747737105664,38944762046103104012124512275961089,816250613611354318488446597952844399556456466489254114783501227267,22068687851210498055109441380160772,2177954044864248418350395662832740449391878,181245383063859461870531700954049100557894309811463,36348465030176330186136438178616584,2931588303825807262225699214616,24015403025095965428340726094665004,40242836246231619959596413208761649,36348613544294975410161736666748215,2901971893276794588750624522022908462208312,4437086614293820249295156974906,981873342138933371907235151074264588857644951395210556,8044251108383168446736858166688630207838259888431706914761862215659442147357751750989146201625917,38944762012252443193167331306804546,30506011848043778176238367545791811,2901971893439053865579837921443282954589508,721432658700993908744435931772929979509380066745554249,329669314529122176121204561909292471626,38944762031595994230822947792098636,30506011840789780536695022758958413,24014927624687332720740317417149775,24015571418791378817263514471896400,1644360053834293193978214742060764708148561,200732819238886146457214738907034752338,40891873368057206489992154441356628,116933333969600481001240466302766316513842556343649,116933333969600480352173641170382078465030152787298,40242836246230291289558373325346196,3169272790188170816862733473174,289792230989302851790598324310127547799,1860302161371440558946314144827243949993564862428921859928493989066960021112329635,707631244428602064503263149211812228149648293359434919103894689198,271180036964461581656105927390750479792,196734181581587359190634474882099353009,341189332348079465562681993521317141822269004660033294147138333733958197864181649413335806463136621946934177032990741575650874811,335777928217826925829983883586451444013049972639552318732637755881319843572867625962768189276890761536532709129562716047916766719]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 101807770128790853962087506838442003712645738535033702055257836365855297507327405004895032500531122356813245788598520591215089422431656285812969518360363454759031677089456929348264559959497241862672174202593054982640666248251420408509670658663995331978161678528474383418969267097566701336137616951043369975100905866772721397964251685148225209413515643427555448367047752126510159223740027844710048587975611406604942888251275014771524383174652114378603664806736498568097251719805379766038948289654510147666955333767866491525309265147668181499570036848930660527300168719680005322287012594654891052689797765942409426313048412553007646092618762090265011487744516144983316588563721579379447467557403606930141401814231723693395867463789385474043761777197796746103855851397876026707802482294405528509863697437733982066845650760149546433135645944341879732153892745454780553026763970272763109586115865646566530802184287191641050538542112628136234482562386448446288979562551500201966164644539807921893154987730010846131541717959743081108170388325435410417981569424760744667192746837885261899304504476489967593633414109729677238011036735635216923825826380115569465474561059221194727412769987411436960915249434584845320824831565789868930117669506479106364015850514754887791649906619249988125247297535542821197833243177972731842017625540683614595948472774036562497804709434282062373782999822239880186297324153507297466205970208253806672836924752524149675455811404046343363721446308867399677911309578890852177486141474260882338357014931081612337642646280006199266051307603811901836837594115050093325279644288014846148048356726250425303253708494424671261100229061061988033010254143969577922606461769572211432684339601619161945235364700834277028471330389355349614781069551287048485977924437551362491567328673328439395945389759287739099026299125047019187112593707272945490880499891708397742783399070121893325755528879779884314872684922373271237217462635970124664433438664088407272376444466608329511169660660795743846192543543741229248874897785265839461427648567817287309564810616591726712099253767937810856666945206673729176712739376466204871506404490812674120048111034698075421297730120141451443525354379411335386294747168180751495665181881465555325649724873583647560249179426089995574402989019463009899359992094551179372422172518215140033991839962341717788618416502871415268519535605783187303552167624732012901737230237786867994788618045134084877629315455384989944327492901942927904794038451754280511047237494804928754171476896373126742071888299367901910987533120165747274495228873932383076393136841761110572459384475813430443505602340346714989134591451382690326383410436676714541115505916441394271693545835913174324545450458456559316476614047413814026585691966809616436535696357885456891866266773018107659787051973416416882381981294865086102555168032241957914413746464619402457238685020846305244289059287157540740566442334248905753842972139713185925080505189375047712993670779243074451983885727783447932083280901290905018552195848338337703187026450911426166977226207463046242934383710829784491360212183982330484763757846659095506369654030570827329388032225828135578086299490903765276721391640294110895753958551755012655317672275773406377710971842576355917084732825037200504449532364979322183308339933289342885043385803397664741162496051854179028844126949495757394496053533659039288148018671050532383402639745118200580513913580564478728539198606519924191883258992585518816932194537951334079156869334093248160861202)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24015403025097441311990608369849867,329669314529127012267511116365095769717,4991680133381109799686920509076,119857585710319015125355296985217002404918193133206,3248500955949368384789242484377,30506011840787713996911622384948890,40242766921589419978316412020594337,265862475835275876673440246468148991651,1034939118742665313882324821891209388379241982497701408195081189320612272383201144086011680420,212690516010925636151978058582066206375,4753995645838190659735691204269,25962762000337853134059480454010543,4753999269073820598275452966577,30506011848043777960030401059362482,38944762046103104066176495039059640,30506011848043777960023795399169724,36348465030176330186129841108850365,36348544277686380020871756803512015,10128755161854237961447852882869567101336816527040205434127487631133176966021918175774578426158881633806161619,136649414356,44218158821613624406017164292527910,2989201167175623515244817310355978806433576,271180037271470711399096540311254210393,4098382322735347486111941098133652336133626432427884400127622570547613538216679263,2249007586555722455362123587172247487412372737207824744507265887203386693284770773914970330977,271182714648602611815201425556213864290,359086538053597608091555693,69145754588291171146467968243645892632601761662894011628325641514281413881806991669694347522903845807979680077682,610775741839181922704682690231353625833058822172732436491441008236046065798627561625416079627291303875452059053561717,271182714549567408672370972777689913207,69145754592773394861103542611290922076512444148853954503698825161303082172770871031762697760320258613077572949880,367551906770712188408509281501363378053,2253081658508391405822428796522810349250603044610594116259930765727711865873975234177494259590,665273642082166178447245039320149332411628600533482750755487905839414755740962164650509554849078566819731,4536115777825355249546074101652,449625587686004236266126370245976246715869492573621024451409814564418265126805,37159692092101738334143883918808982,1426203646406363384273394833304,23853123972658047252902510973786009,36672854840491326993900825301063578,25963197755239945819331059543709595,3169281252668745956693143197596,2931508511770089520916028692381,36672854840491326993900826643240862,5159836853209985630387390551967,25962752096817538851015081432749984,5268813058533514346204580943777,5199432795414176724581936764834,5516497788721093635854842369955,5358072899601013922925197596581,5159816296010221388152397010854,5278658539781617894542712936359,24015403015424558907461287150884776,22068687852418981315028874801878953,4991680133381109799695511459754,24015571384941455814010702051973037,24015403025097441167866622859057070,24015571384942783979584009139951535,26611719832346299201820073306658736,265862475855098635551324661907005347761,1377018815095212671564847581162046185396555404418619314,14274088619335996136739946431877354068587583411,1236409098150187445405757798639782377865013934180055818114506196336861822691100770927887995230959142279093,163706025371154781616953599482190788302644208736182,1256562698866828038033287260561476663292840055053147398543088987179792987344761573149982613088161702713272,904032306555553959089378686600246694100966922827077561,447606166683197760683615782468577704922341420401486074406953392059,593311274940,395348045856012269661327471023153299266032230234217819195042105202214397122493,43829788191502278694846,55635704398676391729087,36573528116254742464,330041766593454182076880833,44217970584600067152969677655873474,3169280052007283877461758482371,3169281252668782003083959244740,4753995642296199598409037420485,2024933629158928976826447896392157835118426316763838022020425126811723277871539403303849924550,14274088619337862673033919497624092194050938823,107872386159347065404812297706829627713147262336835170689193928,69145754588291171146467968244374437918682923339459641551486108767614547931406987750533634153220871462290265839561,269067231909806292355416783049770785017711036365779898933979247944365008628839685095004107,25962762000337853007934499752777689,9913357926827767827192199613553839908640118549013036327623245061087444545537750047525602964117474,37159692092102476203906832300873699,5449921675937105333839831362110656094110484163308076721002393881642244849655920450281721807224651128256960497,198375050858843125985049052809092164434770478799207164975282060220526538162814854752063204871205213224069286052052699888279100548767409084415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 91808743162868970308495444675600395777842252268932181626662582835504238751744066098927420062036874923573026362493689768042145197667551310506244914771843688575739227492416601961752912072707260409354563237115132024341314177990805170403168748770289811988240971352749068609023728819656963061995123637773270662727778229329989101792279869742461161091657958205632537804874202397852670879329525861876280428512596540248749724424626664442035855144979556055626770972461679508558876974558880362761101289362407352627584958196300042277885850523583411250447703172319972768251322399124161951472363639613789785716166522327546097442241076159410211310901281329599949345779801821121544614739115247375927635532251816498299673837120598642702688762418414347348867535651808759644189663291854935564575711914932828778106439856439256300813320045171632308615418953420376377402303792805654958499714480067034298343727168332806057000999169625899470769764866477949250500529251314676391280891200837906529485069627390114157393964653546791172987698988119729484267610486838025650014098778644784939322422512680453099842777091349072691440647434613709407305646115375217944949363850560844533585979183088851984408640052612879868904357310037416933272761873313134971744203267611374515548334002772018538482452868050849050875491994485379627509521092267198842767980342799265429989093758038326121011106968155687599334689999860339279513051448464503286057857511624637639007148810636102257975123128874465578672058226330476588490766057117020481530777403400110507573463621248048685000408281221211700593343891514139351504228462709506575702056324711914306564584530796324304904093510962149657814132423156781728648113332127936421230010582737317540474227296544541543802803747928062595798382873141363401820532064004310567936120017784877189222555412288171413287569967002760619384398397533075426753063972895729181571372756770582300153993079016605539216409829029912080398891755557356809127682883819878329203321558050983470713570090657548070748050795122952963458253322437077573323683537558404171160757734020372593315225834406238948851884770555440846112393179879611618433836723759345065911289661874160018591409094550880034722950271980341376526212755630463438745358117224386844826585546997250464711109842156401388861617466684188752062226170487018382493837113099817441525094213987267734862500605083775010576018174259782511572462094166164351999656997578040569152505732744079441113372524481105047814887099744589863871709409026610533015373215624439661705451303368142265256863882051535770086915261283206135868559857048384669813760426708370957980692654147602410931040951604785405101602977265924117620916206246516556241160290541991672911486073560973898622577260085073923314391060636660164323007439739478842122261028892907885579772044067302581680828934024837451095474371512635828953672977437167332564101705045940671039728482255631752609632562750885561453207895664039411179279576319486374224978468572261339597434337055985797997383824180615956800788491150684676904948111693544889249002057410434993370080322024379527830567098217728491167939036052852408065083677896325576242501971517803522495576212688237720189557394910697539335830856750180082127103052661115706764187448518444058652)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [197404475188986742893102282185850263579,108524213413721982187621044777635611778373124200672,38944762041267400859782167568881890,3169280043742926342063968491899,5189598187856666950699339225469,81210161386983176079985966713885268259634055896944890134868877206821835225332552279586820729707010514,30173862414940133305061542216681384001841063692652756494053038372820396036202315225557,981873342138933371906910622617085846730924689570503126,8544930112406603376482988493302091597528516232277497556850749922392666285037104718219575379991000,24989711405600417246976269611571675,99641144869444530943435627170890987099640912326411895349713377,36348613582981044467807019990555106,388070205934956382462777829,25962128096456084878763556424653286,69296061313588696172671554015634893385892369271626816194546523931664928874065075641786373947686463821128224840169,265865153430275555696502343447651555819,1379937434489465016691164392651520443391421878985333243,30506011840789337598651277476895229,41216362200270815729815558637361663]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 692639158070424665251913928817298351830784890687773096405822047886664771264698913358404120754828667937601665736960160994083873438876170071540928095867132259126303554763371369012168860833964568477989991396866039450439127062164860392817558488176597483053300049087389756256098774766616673809829185807166994816116428560155038740336817293891135173506307000052005594385403030444676591075874483231750464389253489618283664023807808659092597794689684994380535274492768874799674370717767053439994685224184433169590341832789017974105251267417718164084658057335371750060757989498878724231360000690349552781086012336784995047865999269621531876550835488515173478184407400196176339581315247942293964786159582846625091126452987023577254576723339482248295744471403175727131698933289450806520388190646014490389572809909535029062104497817131936847368972279186641357740817231791930302902380688568086328783458820239204219877504225297418089986839762346648059860591099724199177394711501595432491229784842779702894991907744521059325989780078648382968416553822918523020878021458073149085256269294064328331986474596732378131157399608875730333474183093331215837751912796622585340830794573688986317725331740161764753578513753088389636489716551734815412973373513280272340652336129279998962139416597695391337243775212261671093464685568118782104189478525080044847683780233649629175796712321151132128599675306245152921617111143241961563977997275372241220735095293487176652708369948679773842000035242622895337901336850452133262913788913851588327436691409829055648308338237117910860712294144143708525690817930746437288696788149005711400200312982069400652504802763805744561515514490680191672249907297753127058248536241370679484648833841138814037177864815758312255016087432836556816925468037936536805684252939494722825057908716993057693447596556342932223605886474564894920568257178235488300495801829636904517311934503360002536643330713009458399064094087825354637919868142967485272814065061427464041150477346248438901099009667315100369276523820614232038907871141290006226950011159415000585684684912753688690487777885671454752486594851926964041446810965433512924446399924912368606710935311136233915463390891327245314242215552883485845501682466116965867501715404572282272445790913391260316131179236217155745062052367944311337511741548595006410088708353020355335691130537110123334772696751490692325224700230269401981738156931237584112456519169464455288830458633683898572289809450907179163481900602329769907149435192504287693774147239278778711751522317727660249295274235527914176615615394373272847345934136673973309893482642721842396750193917126409925083586126631084932090299983178036872847794678370020789386611480118219308361856983800391453110641514352982266973461723212897211975189634950937982880902023508993015891980006358006306094206429)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69453655358323932248858247675771491606465752329133293188109791473579568272510644746042116990707014144,81345682025,337644439134734347909319231982154947184,45615424234137910582965800823819598830581564758111329156555646569812740484140068182698782178661728490608588715771856792164977,101209905778,20562234534143268618171115171198151971811105414,36348465030176330114072247071152775,24015571384942783979584009139690199,24016680579217983824434304266050302,30506011840787713942842038577437473,1034939118742665313882876961598952633482236762966683570231277278038385903307614146023915625250,271180036964461581656322210144965106514,126048801236881802056216744939834432185314240318187979155063205111048240373794335513568555680231693192,30506011848043777960028198278011785,3179184781248341409571515669387,2902234421972507958992662865102700430859154,25962752089563983933311912147688339,69453588567981377546912961910060968522314961326319886196670583369517828410745754716231316635608259476,417059062588009056303247030712282772632137309386409615815312369062192697416600,679751948998389947358696851769550964850958838954371723387233998670231948423584598360857421693599399911908513482382233,10385623761770341198625959405951899,26044337276614420681155193211132828,8478221260739914251304102181501006838052975433405135938738136242360348348333719727292698738138013,69453588567981377546912958289901639383574632596171840683216319806678067020568519387217243271128521630,81323278121372923525625996601090001804083648108470995785636229106840155800979332342248334518242152795462971792290,72151925796942049122610275877208784528366127607353047298910912697530376685556488378543674175636725950789594487715,8478221260739914251328530830238508069198482158379027021149455092313904982438697760064661667027876,8478221260739914251328530830238508069198482158379027021149455092313904982438697760064661667027877,8478221260739914251339387663739805046307689125696717069699586023989231442031615499770054492396454,8478229413857901885846954061565930672494890894402270589613938256654496870546843861580893300824999,8478221260739914251339387001172155754413565531960154291105142588682770113674506204167729007664040,8478221260739914251339386559460389559817483136135779105375513631811795894769766673766178684509097,8478221260739914251328528069418619973486826853197943350343039350025093384931007767399127916321706,1034939118742739422631007085361867656735522261489201141744634282296880588236025566751820454827,8478229413857901959955700866554395003729896992427667549996564743045832708517553681796970236189612,8478221260739914251328528069418619973486826853197943350343039350025093384931007767399127916321709,8478221260739914251328530167670858777304358564642464242555011657007443654081588464462336182295470,8440643870641012066172685630706346716616644247208968172039943890432059140199696439589032750691106690682690479,69145754588291171146467968244374437931348677193907852494642704440428932102125655596140368328268193953573415001008,69453588567985356254309979720257287999340362189480952669282976005705121817211275484276864707914210225,8478221260739914251304102181501006837249310251846409967193285327770291807497115031793662819408818,69145754588291171146467968244374437936776431376907049155122594362711177782747686127342269767617768203944342952883,9321347339728346045440389853022306131970972672029827514911184307290776591949541070898579975290650395410537396,7339764534965777740599489293782623188282215494622528362934771818364303626612215232089621420832088625973926837,8440643871188158552380803541380285465308300421932739263434780720930845105387833610271487995296732059986402230,9321351819491303499389703892231449236751332138131062141794102881885005692929333797904348571519111128051456951,9321347339728346045438897033380604180909435234356509874235185135070974697584003453073672890540476333459348408,10128658852009704698718249870194032230396698807059667371941905451382395500907082733036163826770420465460681657,60127351070439651250991028728294646205702153020663801559173564363564208228444528231396934139465682514481577565114,1110983392621605205558653349829308223149913545212504644168600090131626194872055171940816855845418809007035,1110983392621605205558289099412015898989585685589663646268342353584479788536131753199437021504476232653756,9101175952356189843936488241801715580680655511990203336775478978862183140979979522683288581895107113683884989,568963797548940112507260030243976945792877310707340612528138851579434495339351081102958063908027728239550,69145754588292264938712496070513166086177351987606033608651120955907832440329974945828519368947504050124236102591,69145754588291171146467968244374430520654966005671345386099663884402829492846636995144269802982817447133118045120,9101175952356189843936488545358567664396527732316551770594473386636583406878039816481768466857118670725946305,1110983392621605205557985542559934943883303942134621400662947027711943947603519683930525555705367735933890,4640544229083613878657881379751884804477075025386125923238243624875015678168403868800540892227551757322203355942674865091,72151925796942049122610275877208740033442831927670203348946772017177598742649042468611279411075888963850443267012,1113222590450936674024595496647588214641155996852552500071873100764599307687185620887793646957399715716037,315254232085266469053753597357311700042647560055157016239199495109677165166244099644862990371972270503754687628549062,60127351070439651250991016294849470710595666328991403915139283576560180834583762208362144774199456706104567897031,1137859782681682864388249178471157864318384559715889602117104852156036253357656239660077220866720790584264,8807603649199423508030416731158114424306514941451059082825851618845092717970985688352517630177739179064138697,1075146929833946601983387374894099093924582741435947378891462549311830709548923323239839896036620470688714,8807608129509527480787387192042082523613626944295679119702573369422125944120258072995021286138086644609293259,126048801236881802056216744939834432185312834247399252538572105894217441856517128585948995736500804556,5003676812428334828020499813820187771503718528870928877705816564879179735887427895202035300669002095104376031400312282111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 103761754400763375896279735285967144151606945391895124740663888842634541777548753252709518125402898115999804803518903512087525735261416099737702932085306355122955850686448626671336593148409112268418031520541444467268019564926872967402440291942324938054404300767098201037132629042612261499579520499362500132507725333802689822971447355494149159211367325180668314895489320597212106482280972107339104797687608814856466081799524159529126056302608567751318613276439646476380689679656609850311969594047914134948505368695395286492385291369524540929835827439549522803734870230255017970500897353778153294218053215706755489187668233429204632484574022856960985137606584693214678179952127769282290480837532403771350181069610037735092039987371794531521087494914753161155347449273752912944054621077293215235095418713099092546933026916377862757497330962438605259835684136447264175668281873051692720168624163797665745384854882694584093822104748624549456476225402187731803495073663311001428255202888283047678381171922412168281321450124134864537301407413277335952358032609170536354813531282400548980853719321431417165989506999309233007578869390353140224070292035123500943876699349512711682954747647342877295963458441863406374225314496819740408573440766202425461662447911033747931994368212946415764238458212501422288664274084983348927142550997927234357328360922640559967697509598481880185106210744046478631081458922977821923587626550252407955742734993883261132286026711243894494926038413227483372474337099645277044951796347094486985490709519940691622757736053070149047142827825381710171721848387919968860923630501748596525751050316304293254811763374536875331642832841729511025043832943301772015692685198346106974322215655475526669473887015677326440400587753806541334957336713022546340600001495697803310321976921918032408299864309134289977039437607443849275715360648324160346991743174451859640108122081366963333501270325633539803502263752432668750164527174047432590852438502318053386141199251636143728439919270900040104053479706539793745380719129152152306771778547321736369024387589435763201254063959165274640311608848324329579401070240425413070346399532593528456252494498341591205666313360418925222523358229740312572105425304263415957895985470000384838899134980882374489795874760644042939620210332474351134620750695180108906029568998558223152223817404753865849419576941750887348788402789342527420024266617987748242631111086684866257931380456608560497556310209392492559591641090384452797636236280191341716207500563519398781747344768756008569468018798296491220457840042419620114965631503029637985526826135702503333008367138188949915228540570103911354314826426025266077432515346394723534498762029588926305489425514745074319782731008247202709385531016976381799267303520550549095107285846840142528488757226372337556071742860596964528407855990405401504000674469194448813554491024446170031592509260382908530700918517431037228931809653729869986232916225295184560053772780010298587331800437714852732470572909999975456757160258002231730082962387957716926296762630532553873913493307124434069802458271575177434076641647250)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [329668746621658110020739245842059762740,8807603649746570026838073152832932181827690137704305802356567562656150740588166452650114841695672762944822469,15386816557236548102565520622538382835121048455295088360415375897569520428698666179399048679759112,2765985240045063563446242651354296838135049,82977532836717522870934674288275264264033061395797329515043212726107456650901285108740002673577246082492568542474,36348613616830967416990247798217995,30506011848043778176238358954810637,656358961770013615299710450137384670682853320457768871554216956034169197967242518967246165136921784993446362163027228,30506011848043777960030401059265821,32291804823107943934244923040177438,24015403004543193477223899436588321,343610791872621557239770770623390915874,877108569188086326858592598543887985618277684290802119848149228837,116933333969616434252208668891460359412122296524070,23728934877907250036687133182407866278515842344,23418292496182222813163315893399616259304299825,960911027232220818239393647272359377425656651473591612,348271771580987055188166378730661354813,7847263242607742227210763747446380634049648053007063194946,107068917050387563242925899095298320969759679980099353473817949,1595520254550901872460393870129360730479366339158973799,2341268975356205881830385299460412090523000,343610791872621556206735088097146543482,5120677323338031513768032312701,2814859607345034342104000622520375800077695,9101175952356189843933504302383234244522685936350524933521235432107066843576325958274823112847840509012581761,11304204977922633099535396765268618297499187151652769602946,38944762046103104012139896580644239,329669071140206931710863664183571389840,20563339771269161309761520585585154725876178332,229280644392437253138326280942191457588549248800954854800133128283685658309202803796581796,20562936876946727086981834513901300878963482026,8458991859568932638265569890690037092041368310989925216992796163653581647884328473561344100395569168506789312,92604071785872735092789492176923961995783433100130318903516621,567673334280918599046525325678305627840077671866623072343818869138915587573702284123299616023661530757657082380525054,5568289091081287912959692483376415872873726166761636859931109200637297602335796339237974442698773027295200572595389963775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 20529491268383636615708688159140320569319014904770180968736658153728300806804723234980340556997959448596692288881380879024391027382865449518795170248249277912544454521748022398206784113473066715770566956581685893835261231037569388647981350810831843242093234400786049611712660460953344567922556692826085148167466742274841103923228027986888878146675729250399603846911376547280231180463126072096769112037589304493641429000892657256401389714751685203346284388195040448822368511648169558237214159990718987288775921418231976187013577379740608201335267113334966141763346039698071409451412311619456807238580509401595987301446904564963744070123454201386460326645542870088184039362920376200007947123674247799805528313917264170320371212233062359123085845496919576121942142091847528598766986034259002490747281872268605187700084082480645620379701702062806596636428946528404550233489825548745443558044094520087729852731335066346064966971630648904048498739753841635052807770878199170341316193299060436411869966025988442138985296278534195456342900268330303969106623621705114524907637910506862118165427046200817905617079513114971260305153300162328909933333320924301024339641790119242781076442021038128910740054371818886546229249605565465194737185480294589627341858388135388900307714636812385423761197940361700778907637639546096752104140341793954671094567984945713070528487250893237030528318721232078523010779237981194266511573261706239402328897731112131345169167930680741854706943457153555022969112594576569941793397041097900551705899823060878017935475148290299570553831575877133567453640998502871799791402039121248055196526582319291901978392157220105984646949571417305293018388444975156476853188430391260864826986124938299656643426583441398330990127630397743696372307614777183898804490087998674730738518776590386287909229416360608724188703425947628592064885453413759692670845993013096462388302999698848214503928692693784910102454958432368784065043149678150665742043535399008951058937855053666775418347561340884868507362060636451967229346054989947073613018602333646968798140968262295780429297571429350219834567087944063397358701915414237937177501609692695658803369289375237987292275418468585568347882388244451375384885215935811787185506625439600744641149223716268542145578864729934440648465828965395357609486340953455111361224513429532382070140365579429198479372025418674443891708182716888087342197632022362088533737036429268116321796976140460030392080876753692950461194752145464667058694428603584846196500194219689829440795928768249915965164390298687574705354211439585682676108720420503807935702034997532872405352616735877499308731039405554489604837444943933711723935396719141393829954740620005992632366921981290106762092427606247875688453362249329862760785259827431349570206996413485007129253805609640266703918674063764507911743689532379686901517367293202520612381560655571326578577532232667234468)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962742186043669650285107191520780,15386816557236548102565520622538382835121048455295088360464378552248129244811201478579813722726032,32454083870705731396463146419363475,2221506860865688624290464253700352691150500,1644360053834124854685791491456983064059561,9101175952356189843933504302383257765453420385034099158383196622331679158347091939138836183175406975252012714,42269215107799165185415462130982573,265863855375867962913309200400767262441,116933333969617100732574493059120497116948065427238,1137859782681682866874865360520089860374458791977191894205020337842785393827978449926570711084572474449717,126048801236885781492040523872804263883271831957234913963677143398454664632589641977156153889865703423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 605229067066993015097630313772915754441480427801995510940933342376578092645042373795717724683500377799160678540233256951482610970974842437171618732405003154235488755954607273654971225826576982174740223432194431513597490264582087030532041818036799094365472043171968768571796188170954383362912377025894962542767709255740107196956283334819588847586400548797670071241927967396094456957189973311520275125639705825575330615662579880146048125364950230685715424457978423408718899001262059288163253967029882270918059023886413884711703224830847204166372741037521194177547826404798259270883974674092259450478388769420654715283814913352946138557972628843565080923329728053521595891998536154219188728665457666594860362822679835205057381642857696807313237493150200805310034836669650872577510505020623691059107402947361689072564977126721188923380192285105795437613853448486573530400237425271816488073963993858851873639042834731342911725284952385017068748707952235952019529153758503453791770594487333545782230420161640111128442173820037330636883886513911983750389687272227256733363537036499743744245610069653835088562561286834045772329507587015403362658511613152555995528069584416443337865184830879625826287325242896675176192227259983135107491516871987628386288478863329927483442852477030362517145734709223554165404157791394452644998619536745099437792120022474169655052818648379792509461928376205236887301410533805746393476014515686592260411143590628953475541957890623356832965668884002717439073277581576186115578346857410523169348907001533760154654134845763347159766220910349326439464558530088317819671893771453512304144344211819389270098817608413356354245576259973567770544001464471979906325191535034806320437499305446014456408469931654442574549138963191214991551142820233943944659315769617275781298222063366959427265241872015894355872004489036736499600333185647679815737579907699092151402071142058259347701234062411903234783110074233877714756121718463503342395781902292454844408950813011916704565478494371859288038280154286746680232325194691478793239877200039098604094323242634272457195112503556178681840778508208838473182061676106515889306640370572178332840491545449714536267524224907801646328130357559562809838713939438393918467867340082614656262036706877993480136630427941481637720003214259146866984167769206732407392662379445954423844986205399121702036634593550355813514768540254097733825612717957019125927877351638272910021231867566793647818969283879542833657037136256269221758050020275392887278246757284857539676419750975802626136964308163552822503320085982440966150849415384846572907281310269042408829135455847912607567131636265270332344198866798222662411423052119712528192488002810254280099692943894318275064614277204478911015893823655517597963053785822863276255118027439717919440077614171777120611433510484195965956394440711645209689359229367521162527372984005404620208514839368101847710060734582493)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11062487347334487942603347811156493484757688323,566724052806737864362431353326812494891675074793285613344554080287257913988610020900973910121378205507588,568963797548903444864735994666774485285087069693636685616961488182956194072345891364475245844164161675269,4660951429520917401659474167810546661667423033074634702995312373180182432919094123049010456255190719514386438,4660951429520917401659474896355845408582954046915501020058238520698402751583020569069815820603336313249308679,4660951429520917401659474896355850836337137046112161499948160802944083373613551770971255170177586684177260552,4660951429520917401659474896355832742829099598704557863462565706314232032915174962335640773280845030100148233,568964344695389652982646668605523176941261793464728080453791986968921382209516573819719851469533465387018,4660951430614709646187301035084000237257747745096615028474753999598740955902370257220856499913432864070410251,4660951429520917401659474896348434714871765810408392477017682494595793472564419572971290535226829872952352780,563979396200006619901617558972842790884928896114923620652593591039482356892347200396898052304091460814843804144214029,4660955911744632037233841812839990572349908993017510076178959394848473396798456191399247872667995817407258638,4559597732152792303442568960253517876771211974673629104540912799605136855364123397447314603798156152103565176578481692690,72151925796941501976124067759237357709906808915430528244968646766064265950140626046748324484714064085955297517587,30173862414940133480307779379513895335772078626008204440394516738431098644147608854549,568963797548903444862793133077512585472873420806408988311127243346711386609619895420425225335347070738463,4446972005443589870698123632674,329669314529127012709926804134576005158,122767925149708776989299721596377212268382416232918602870966555383750524712147410042536012543095316521,568963797548903444864735994666772939226505521939471700744980800411705768339843264141535458235979005009964,676028851321005660452890693548039777050363763434879283122284827106608285971626228154623831626772454708168588928327729,196735561092470088985931060166139617333,30506001937267399695855022266556471,40288013329350044786745,13069553010992042246355860416995210182237063697913593569341,190364379786527528689797573576860951731489330012246,8807608129509460690444832490163511095584588384142784266803875721134921940488515079330608948084951689902268504,38944762031595994212790944479879266,1075146929833914002445119207627524652349115510123252870979191915828090070099200217924612277377508963360953,8807608129509527480787387192042081618987929777762902373054252989047845840448502872678114727875711582787969212,904041075565377921906117698301859367216473538402984177,904032306555553959090758058844574930838964656335495411,1110983392621605205558289099412017113777822560730342154169375159602018311952222288455092447552050452078836,1077387221488938142399927465203489234817761003131143903244842517070022910468429339018723859105402125918454,1140100074269916660295535849059405674605167077053714090222042211897009082861473845489388428917007125160183,38483182627596004222761582015368379717626883046593029867036491037943157596478912971172321783582369551884576989434,573444107586085859280252092306078990157491034348325931226590689863570850046582730524938271342126960845054,8478221260739914251327623443721453440709933085305639850732533276955286638342822106068336469188865,850780496270947030184693009000118460968403774504092543313112047876,563979396200006619901617558972843701525793514347802087164579500645081897725771564124500631288209096679240374679609617,30506001937267399659799836700090658,36348544258338844324355649970381134,2941604261325332625176505393502,4753999269073784573876480516479,38944762041267400769710189517480320,27098557074284270877397169534640513,18056747377265571933914872070367159647184866666277645093745166706384155690554032267880792972173699,8478221260739914251314054058263955449058537189096985818852964713607252249391042886226931362144657,2232717268081003732525522548519439191805375988619015015193750614903782093130460930100743479698,108163253709872121097180694791625973284947055878548,289791500822561956476607513468725764501,22068687843956943137421666868928919,72302232522239574449195202635403287274014111002622471511311557090559896189463140227884549061636420507109955838362,11285532912274036135745839556433194458132914588,7486884405365938326678674849731058698909920182674952403583190510090951081125790296026370918311510238709260701,9913349777689701787402859889299115543395789238273595973824113704866582642742597310114122745094560,47371563053654512607649,2817204368148433490913963152875759526485184781379753981043628920610302904943912458086482050598049803936054835796564123335651154305445,117293223019939310667490138593108784160215018873254,117293223019939310667490138593108784160217434792363,131516928048843311302971779436843753804027355258783540532155324558530807031155180228920283102871396782,6694332663857071233732945315622353086419219979769395388855,30506011848043778176200983613022652,212690516020836410021160769756261556669,8478221260739914251327624879406042952633488322585521089680464549945782008817920906484948876239295,4697654129618955504836554087425564145456013551662227542081783532366399065312811550162754856117363437274767809,340174603066268696283151367966850207524466668227660254850737586454299049828807,6154885262410789754812506545413178521960051613177848865226,1110983392621605205558289099412015898976105712256088326371008846040969973199313180988166735263924427530699,19554471368832030211571950102782414,568963797548903444862428867831593845588348113377282998982301490129291551283269433324990261064442518282704,941986672533550431836393777442716497486291,149554863944829791127177689627512283609,61332557048757766772151704368996832861470066136473210089981857159184262555714979786752173003185652721530720854490,33103031852386599208192030580416988,36348613544294532688310568200708574,1132574708316795968929658889488231364567520,37930847780401145717218,47375869011728071926243,29202527968827268621322104593818500042790177927533620257219192651428963342559163294181,38182514110636175573416213473117024290332474364153003456094845346140494931570147241608516509454804908442980032998,406203554222010662982287250867717790627276291296621622073741253702956253028842,8044251108383168446736858166688630207838259888434630319449937595047066064666113224698965174362603,68845141142178344207933689095326853176922703176759156728252860794335560215245925062100421109335894658761946669548,3179084428597937832759425868269,12177252340817508617384373940791677836912239087,197405935978098177416615471339745059313,107066489577450831630405440836474270603173593462468647604822515,19797880099580583540143125543133684,9321351819491303499388211072589747284475073863449271699209689344396903809117064182405242182774092250906468853,3723878398533908756916214211062,13247584645229734153758707199827817894684762620,92083167579989791896280010764055662999913495798271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3118598568145969380108828875761711090418368731082839688164298875817272640931539478542351371422425964755545476080531111790873202932172648543926733524149582082236489101307495732473416415380533617557911366812990063452221109314755054137948318443786404811524428636746964658227180906804805191659233468915400010195445432298501407400717113590989788612678919250148878893662315113269044367812825648429067396555037427514379979429919744245147406505453924748313960451037299642784362519955787213108179023407910341010433721866177834896815159014369223215406153753662151793687728727959037211455489182402756181994600222734720726949206415493369504485020376763740626115631039633008698629375054602825041167427126540708751257406931714652775322391611589301697178610456251557753700474985502153325508804441031979740758219584774104726875301313359637720984306447483904016532089413139480606786592000148388247243263492302923653124298950862561434334187188385923947292358776137702643280021066587464939137153612276981280277639139300779329104518450489223108599570190075374813125257725063112694905515001361441781788775653106963097774377971116172828394795996519636493527598940422593385745544068291663315164257309858132453012449627072986900203175664705419294633381255468054354761812812323179911052231765902511123167064744595533787224583044908415377240174506144162937906826960834929259840213364292606889877411608917005613040345388011464581546495750385020877683955806933967833103527521524178844538709726974370707870427884985116362514268687971954756688548205681215934370125227253838430093100491993099832839975767492914303340072713971259643300972477896977903531465214236372097601209617798021740119480814379184506865881986485861977097252956352770134559868834005936664339500017414611464325364449096074069431949965036935204558761422758976543597904283324401806291406557637352557127734131908055448576939053155671375009369797473362358367782633986710531886140733894639669862438904608833525847001309996961901642054040893273293106169793766007523357157703296678147503685223658034804843737084799865388492792396592484877279494022934728241042036289559293649949058742023692558971431847603462718823538494893594936367971103584845154028131329588204729569175834823154674005473828071549719812137957348026469305382983802933918874237806831837003057840872634952510511056107180248415336521349788171462597424919679015281889435471445385212356200955322241021001189080929464964095338088803159823399697678536718722738274876232173790389971753047870302904140741177315924674084989489225410196433018557821013490600050775118160221995112442864289779077964616224765658308065402286118360303719766918086382681070718981531992367236090089541654028645851937743433839211159464479222865245501781377919411118254148322591133946523252594541729505715648686707999486236642389073049641835751771941191053323633458273652833997446604939012072816819028296630902971064041299000879598179353700620982942047587598374780265781098159684109304188837901212599709398346662261189719151089968528412440427209667465116495982693283619335366539618933709038964369476258329198490391681003286941517786197187048627927668887962376153258046990638319968937746559165509270644320555993944731009836971004378209492244444832132919609419838634392158110113868473173244942748806315123953364104522999147591551095977002572712957506898416372897619250180)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [44217970634167796698663536673530369,2416733410593332912086616515075,4437068485128946540528741949956,135891429498405355715893004961863795732562987553749125234886813454790291790593365954596326711922631173,1110983392621605205558289099412015898949116146104975234373604638849303918711820457113990811291942832415238,135618023157807479528903316882280470446989184882781232073338642169842436838440823873916284644014268935,14318020388176185384215104365935133688061862408,7339764534965777740599489293782623188282215494623733689079583047925972910467833830462025664662163333843100172,1075146929900704344999821152916002473116634480860166046049823734957989319620766057915358753696848233472525,24015571384941308276095706829726223,1075146929900704344999821152915097847419467948083419397729443360677885647865565741008800491321786412147216,131243521708241455376601465774844317913709385033959021420914452553027466248446453735863950104204517905,25962752089563983933305315077923348,1377628529330326676726786424707116045312534,153389001326517094486485261299008381749614264532854907048627687174303647983469529419369194703477121560,110356576607101797107680383093341082296983585301018,435151576531339711838179997119889767590593787463031763083605649704934535438877,2060145019929749903983484871198,30173862414940133345501462619460628797597133990245772126251463949963326101331430711839,1617136797513395282441248437478981676147232,4697654129345215379595180642740331400863703298063512165984669142171827734006724608527775645150810564739572257,11196324490950294882225766679309226676273095262,30506001937269170889530877608206950,568963797548903444862428815945882358904694170296521935245554681987301952250094253808720003949152916579044,25962742186043669632255315518956262,2700651024622568861946400533498435154125543,910066066968730706679114304947423165629213724210617452757539234536,2535573241235889011043306939119,980554908393378670689491460850,1393964741398404388898849013837313238049525,319035490404372014490852825457639432950,38944732321035051327637748905190135,329669071140206931710287196826682008312,40323936174083364916466161992639225,11285505693007184423805394908505548809824838394,4446975634582358083198315799292,279013696638002025198483993029220147823646285324003871508829586713801984611108287236121342,36348613582981044413735236354482945,2047280961558766867027765756444353595351810,4753995642296361760984998617859,3179240392720226253803887207175,343917014549389605356513497589320538193935879358336425140607401586178579578837700052676963907179206029300287560147056527371510547,122767925149707284473214866297964444925539314476283609009337239857183962968144490324978144729003827991,563979396200006619901617558972842790810809293249186807371770379210944101168292299247165397371183777271406897215415065,30173862414940133156781835547230259496111381347059690017845098856298415485161767543578,26611719828719521742976185782543131,69453655358323932248858225056705674905758727884026366032303388022608092991662115990194472585938445085,26444821314279487257932782357251683245601845546503166192068418981747260254205235927336683523966739551510947445509916675121962,65898538462829946319602774986161285675909413045474515086533457611544825264523556071896969835794506539,30902363249524781396602142008829538607609169796745565172848238883887251035381773214509,24015393153007870083274670648599343,60127351070439651250991016294849470710595666328991402709813138765330619165299906589763772369955626631396698727217,14318020388172696730525442357800960131483149110,11196291815866810011968004041531986138970039095,337644439194155469795017474182196634424,25962742118342347886217193354470202,38944762046103104012137697557390142,2341268976410901087159471533793017685517119,3723877189607836898926196859712,4753999269073784576075235337025,24015403004543045903271312713065282,196734181383506071096749467152341541699,69453655358323932248858212390951820457549391493823477913631302986279120952329071488700157402284139332,36348613582981044305651044321108805,25513157709174282682218376104739414928141933905928956340708171,24015571418791378817272311907099468,36348613544294680118145767288316749,26611551471292768440255411527099214,30506001937267399984085400833794897,3050580465614672569824460448597,2341300876746955265890076960502016124560215,30506001937267399713873821238076252,568964071289049055106155929343899475652254800924369639996702582803038926618348783478781242208462991106910,167501631902774783491905689480229069664,568964071289049055106155929343898923485550908103877987619691148136584481041818400118055826755213146039167,14274088619337862504664399796668290998189958018,568964071289049055106155929343898923485550908103877987619691148136584481041838211995715836871435318567841,568964071289049055106156114619385322195906405061498908853681605218991663816081546304136456310515554165672,568964071289049055106155929343898923485550908103877987619691415870752768927430313035176868223152027706313,568964071289049055106155929343898923485550908103877987619691148196476172111132429621589671815914459341798,171958839053597483062309949204763756134925491608803690697348290351879752439625211894802420829704129484690964286008610500401800191]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 26409435824023165784380891888733024459852149263174715465496903050861586994641424169818743685742838534661455326476024840667798473157177158931301368079167570196621960801832252278974917042905526445487315708375169185160474141019063863893432270518718860163051832241347542792557986188535017821345283198599848811213782122518302918373388425639061528102755469461385993331096721011448656130049493987482393426432392794331370923224114095036806833879232219980040503366108625259104185403428757158834637890974074998004768742413946823956653653652182295903716123471180276469010764189648937675467809830224744779149286558721163603660376679068506463670155533039442265831804104670767869996109219038046534524498844324531177352214739825666323067650384711981975316413540524950895055985494920170287735928291364529139115406113089602170809140833481815868325488235033655388008600993998910792422713771419851813950643324253715157274900234805109219287422186264325880167998869133755519658117901563939623491259561177704352668668909716466178158555342850983894042966680603950941850857709571410733982269811712080395512846036590412274792758640241706970464964736839957300313661946995854788726450955331364112128323058297535664332458595993001094445595857617353347752563104529140219856746932656288661740835969795245705340588618888177794424312326351157390515750193018327732030564010791497643001286889466020986630071636529081375247479954452203981711100702956468755741615976900844502181607140844862762041428157257170667246984649877692153026790661987803279180995752381953406338665448588926115328941975243163729405442271846383899977636533965464472049576318043047372152007412996991633104696668311913876191512258134486567188972702198396411387074400807045945626115735111339296339161418750587462041628435923308986700440633469531642923429538285805781410265626766617086509368962779409574795798207592217027045668902490617792072488541525317452303052136577380456513920385131382982498134941352148204901669142602726621192325943470302884820554913396109355407560056787843808946979106866912875303857385777814048626447829583060072133847279165012550526795848952435304369848711034314666414584273843903920570613617849550069166258914930087260731551104297808479929134967425849226965200561197298259622761617224091565265056024461129949804020789908851760544254294322977103107651226398487545394544462844129081953030102736019244018199273962561634264065072592084638248024727628095531529729149771044639314185435010467542244928886563893832304215363537131521849563680588961293985500467395592621133303887086698291429109033284597846850307518567203083249809177640769519478307111444465249627204722482509100972612215817755231305627147679160124977484848590214170047119848873362254800524597377208609207843035246241932974426407355627783621602723929231063827697797427902001743948182643760120556559947578369221657539392384534014956024620631274429076363774645427480761555830307353458353700283649411958460846115622561473497236822465258042203454004224857921555249720326792441887185483373172864099514208830281869089934539256107377825236996499683242842842700162708392939698527039660245590321239996241030192121366438951288877982573370396626868502411884590696342)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [32453915510861569230414072198472839,26611551472500956498200073198609545,279012968033415915918301260685712939432058903541635528618813775795156028240291540408312971,36348613611995264102502930590770316,24015403000916268444427422236157069,10544766659305177203909880124860000036937766334167423394959,1034939616673089504013034328352476083610874244375514513412219727136442960580436194173011469605,36348613544294089822331009730651431,2971906218049675998809687093161656349484247744282687445936106765611244762504996137,271182714648602610782129703237834253610,36348613544294680118145767019423019,1075146929900704348979256976664173420479183311902056695846415390563074274926529786314108499857675049346348,26611551472499923282298785941792046,10128663328764658393031178080562631404627445528519752692257159801123367318277438571343453368894890758549644596,680960565339811370653824922211630528436999516048964670506242478392489278034568701332860737933824597985688038259402053,10000865734341421339691336813053644438701022145969117090165615415358897612355156746732620954142762772363060558,2177973983284185192088931905767614252426576,239230508894945904203391116183920584438846734854095906434053626397698298439520263749084503,329668746621658106478640128922217882969,3248500954916242623680628401499,1377623211525729327059155471279942472181087,365738052561115272214613860561587182950622586747794967540323592386248357496999093536934401035907699624014223895537007,44645758369276766627760481024370204862947329688791078621283245250513391154910830646071018787986843980451364840871,1110994602281569718494097951639276675875800573788434618298965955466923829143842482171481650460770907039163,5449921675389958815032174758080900896275640667227789766603958355091194038107085116516564852101054201017247197,4660951429520617020331917571785522085454718212752619369276031080831522062992850151644245081512902025562662370,1110994602281569718494097951639276675848811007636978235326690205266841886321713693262273043317581898950131,119098977316651069757109951342665959193271875804486896614531299711644322271167178472419570307688461466711018774621062212528439150362490938879]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5860187984467107581046063398048263112738126788051437325218726596598602276709649825466096526456628239093427246459723892129595659001261577672764119934820589498891942586744742345598105260000605022414849032820370666138723767501203679723395012028047913010322217394171751542921832089840162813464965120022978218547353774563187351942451070124852930826983329526884658755669538598581841431875143159781669531611870365051007341484491050787816311826554667415152472317276732390002870434694939930046027916696814605816040949309469432210953491998404174086381626953246717138981030372341237428657434569041155430590370530358869935344861874990987081621187477801371427475768868663949454581652927013112240822695223957320102031145860433859966868090405784893911926121509845203742080732043078148657240926788061882433810706650797896539814804815156165402650135317014125746357693433658979789300073658392181838256532116690248564414004479035641459660990134810112355230430325271080540241117338397750550066329992936145118917568524261398886007196137079175320115586728569418328570707020678381270182907459135712350979174788307128702367655022403627718024964285957872593941086765078407583413787267485158932653179431766930717605134278918322708017713985967365954845322888799278493106246059195732279616695664202443534644757983499543076000643435435581486395394481338964422600540590775482154370610665139038016102944634225850441132160856483411529127187148076330191244316183680219698530913280514761872097783649318665685308495731143037214449330547317407106584591405239522322904173568125911989861149497237949301522220099757967938792267759762032861174301720044721208217113167383324781489387415694272245608016481039146565286642106893738697291647074465914497333507270417585779001645401709902024747703968137922568639950945896028684728182022415871372495963478323478168451003538487128620009889414386721317537702705821401617804097735279778568782206114202428045605932065188576793388750440890720817534792302630338254143870278045182796023303514378839602298658604391027130304711216613151722545640332491049320458435010908401201063924435881246246141737704383663811474220905272373790050631985926744678242522269436419030716657255690729373529625795722152007437365565420952084184348413521447973637983021378988494076032844243087852465329918593795444540928492179381126653193754750090163699723025622028368224374741953097637042132806445967766589408407386375668799899956541954178659352790518313638659890922099288799415884395427620056480450226959963243007509403228682757870995820563760617333081304764483191516495447430183738417904033636351103158422374853870919205312798768651173642186747074230291742648890458985320575441271187889694686015743985076489243466169349542651369996052578929418704881638535939291361771598156355083902708207657228546350452055059480977839046102630408419666583648391345705781649289256311546343906667820313251736)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [131243521708241455376601467582880883548588237877612390600319765319155993538052811132867392774680454725,8578357880238647214931390148951641884450638001053899719970304406205242596622234201225779753363086,135891429498405355715893004961863728329403703624462967492763615578506565525164315668904181433364489878,84329412627323430057324531764980353199124521771073645220141561550401383353126031149881869236174656735343848564424,153389001326517094486485261299008381749614264532854907048716890155097770476035672292459788149501044425,4660951429520617020313016860184202310199087005824618043809724676276172382131542067126595373916918487902693066,568963797548903444862428815940454383569224488015700444800991781771993698990637040843950462762828802664140,4660951429520617020313016860184202310199087005824618043809724676276172376814386655453980027665590195469788877,4660951429520617020313016860184202310199087005824618043794750495741592254897675301609643626505567787915781838,568963797548903444862428815940454383569224488015700444799163878874705421026681710303870973056679313254095,4660951429520617020313016860184202310199087005824618264513029631693094786758875415312526910974337825258972880,48102813046637625124196875639105806522964177702133125618513411031752799266404156807024511677771747136672612067025,5871925420732131973168563920789283022822775596758815377213026592709397274853850028570959944907497102746166994,4660951429520617020313016860184202310199087005824618043809724676276172388113635975439496118470226645667129043,371894615992583530460513845179722400273268143529993487142863152046052005319749119565029610793398588968248599988250324,69453588567981377546683205070856247994290098634729058203022934432947439090171107214827999640707770069,568963797548903444862428815940454383569224488015700444800991781771993699720883019574070862678809120974550,69453588567981377546683205070856247994290098634729061491981563028547130482662882310848159961260861143,4660951429520617020313016860184202310199087005824618043809724676276172381466928069234137437465014957762520792,568963797548903444862428815940454383569224488015700444800991781771993698341599933527097009196515956205273,4660951429520617020313016860184202310199087005824618043809724676276172388113717085266033950747671131037214426,4660951429520617020313016860184202310199087005824618043794750495741586805062730284557608293101385013740545755,568963797548903444862428815940454383569224488015700444799163878874705421026661898425472931045722881631965,4660951429520617020313016860184202310199087005824618043794750495741592250245215017467899495186236709716207326,4660951429520617020313016860184202310199087005824618043794750495741586809050414271914773763325932464341362399,568963797548903444862428815940454383569224488015700444800991781771993698990637040843950462762831218583264,568963797548903444862428815940454383569224488015700444800991781771993698909507402429048633161862860613345,394058244478055425017420805235554767036122543625406181950497823307005272119175537673081614893989417835248923512514274,568963797548903444862428815940454383569224488015700444800991781771993699720803786575115450135146343278307,5871925420732131973168563920789283022822775596758815377239969741794852420880408658463991642310684832040068836,568963797548903444862428815940454383569224488015700444800991781771993699720883019574070862678811536893669,568963797548903444862428815940454383569224488015700471742312964329858093887529992867076634457213409273574,216637298318512675985471852934779541037558255705744258653822140296980772851715232140269253123901599646260844678588151114292635367,568963797548903444862428815940454383569224488015700471742312964329858093076253420598079531805186824709864,3046560694211244281532529419712285903038612631797706646674333133706885443967059392419766993190411596342084820590408083177,2743953286622934681182226391739099925123192383860927566946174495054099049036975441168656563630928535920179347686888154858,4660951429520617020313016860184202310199087005824618043809724676276172382131542067126594045715316382990706411,4660951429520617020313016860184202310199087005824618043806731520922918692955060920589192426292663138054678252,4660951429520617020313016860184202310199087005824618264513028535566866788581930151464146193807160450324997869,4660951429520617020313016860184202310199087005824618043809724676276172382131460937488180767235222698897549038,48102813046637625124196875639105806522964177688648215570129128821655917006735293746756173996984291698422726108911,4660951429520617020313016860184202310199087005824618043809724676276172380137618943810805629677910004370351857,69453588567981377546683205070856247994290098634729058203022934432948250386552834839655874718175700723,150935252962367527053965521713924088158379411609398237422324136626671714584007401518267377515294205686,8478221260739914251314054831380895669088165004043252696884466038311315926862437675256696071628535,568963797548903444862428815940454383569224488015700444800991781771993698747277840997219267133740941420280,11062503686205093290140650945922930095686756089,8478221260739914251339387001172155754413565531960154291105142588682770113674506204167729007666938,65538393181150563008048395007358165863354106192125522820657495927897692532827808600780558994615183991527520184059,1034939118742739422631007085361867656735522261489201141744634282296880588236025566751820457790,4437082994599965177304870332224,329669314529127012710233048909237200706,38944762046103104066183100967593798,1075146929833946601983387374888671339741583544775467488969180303631208679017721421800490321786249542739809,329668746621658108987397322946716903266,8478221260739914251304102181501006837851862966612506028173910026692804577771163269202461702858600,8478221260739914251304102181501006838052730222144879812616655288235449932101248862208140584789865,69453588567981377546875903916720001034506313305960240749308545444048173880593614967371117692385863530,8578357880238647214931390148951641884450638001053899719970304406205242596622234201225779753363307,9321347339181299708066027965213390355125009672464898164680752687658852339540210138436755058475989311913305964,1034939118742739422631007085361867656735522261489201141744634282296880588236025566751820457837,1128900803646213903037069546474394957617165985058413738372057935330817477772952134803688087645962778027886,1137859782614904749519232413889153511944095165032453699675837945861715539431867539722301940786678898730863,131243521708241455376601468487506580715121014624260710980694045422827748738369717691129767836501780373,14986318988001377499171736608489943386123619234139750777255063321155076651641615501789393726842784,44047383257641706866494606411940127335921320968024920492726090232722950453825154575257920536344043501835353748612268161083310,69453588567981377546683205071518842639733175085024650298529624266028070343029083716884766107073882031,8478221260739914251314054058263955449058855960143203507639646868389453909479137669572183837484976,20398320386677247784456698368976843490279478914881066462244889955862043193008323238777158558714247557606731874795139397529806493387433932,1005714842826402074901899421140805103757437382497179342283196369070602458754547876142680025565087878195184,1005714842826402074902142269584576250633773722773578143103143366505286074459100352623167290114360979073016,8238815992434119453773973589801713887865137282914093974360791732948313041241795201710102855540473019186128894,2989208478740847198826613683041700943865855]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8548845904290391218689489927802463764741866494099725813356202428840643062812778414101298256014378224442880610969800899834876154746800454261790159924894050610419013016244985053905987112474432242753989057647958244420308554516968747096102910100875030629533611008621181334518686909120752915965470783332743023971595064876953473723999868518200920803769428972644183367429063033855809579594291612577286676632211407355669525369302189358601005579374061931967367474694011278639054671631270640030694682409065647586443072836859706746942211474809461444443276999097035557209161197084938070946312353108793237602688587673146024568800370164035946713106437292485915266002284166654108989218930198433550405843560712167675394429164041410659004827646539628005364638915218917240129283548864891972531120916829781940423915231272253442355513790733254699717366918713030449687157270290580041363232272481346125718012899076898114261132214201830973770415054022618176886396857990718903135444262731748905841354209673313306874090496913118444562205342053210469129715112247286689693517256055757435457985297795587732483229387301674347849332050839455331531949939778519612824237725905747155035096299506149213547147870124110181559720437729113674625557252649033675899217506215143786216511289419725936183970969464977917070594942806554830369212396182691022977837887215491222872177181763684176414264179637466290853274221779581446220876453052383881101739831096293022478965900913805829424685973386557664716605852723597925611928528381345968619835945348483573057959800743991270015330249019215042493788990010665107042382834126212950880581969180704787301306779408629180194031225772269756897457786432812585510623543577314282883013580321405504859122326449942996825058503787692578682716209115298884817383680144361939094845452410832047731295124263479561425131876496369311483303012731430750034120339261199774386212736668798131043717500999848534552483842352986991601607990273831469069801533168147422966761788151543014607251056354753067623582469595692459260632451953474026469443181173940079536788946193328251862957690736053620186326841431965967261467808776966687936287689167891546460099715391053947042636544867786054902903493875952213374362197276440490429592446859637023662558387260391784233331789054209847129496791140260758044033859510736465449115180678138123229643723078343145098881687856031229684609891030561945953325766639806938107892881506681843198032921684378620144524087750116940491735146051939343482848328865016347951525037643559513745776240395790069908455434537423217656399291945440756123851721261351411290118056883715430908300658177194569915210385303377829405199372957236099616142999195125786388782614203315583094142915540563517849523964123945559876699660478697910909786710723988788350626610655644153429526991648168830630005577798167306475029438798693476322650013602987324965938368112583620694390297017833559042041198538619248393713850200011521593223734018514941606578548637869580972006506076510965015770948885317996223681413360993990305778495067442711957749854759118493474532377134315673751166650680851456895522895567345121865031203330986232884)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [69453588600582905957958332984096366581745700727847876781208557940658700358998144602885917420258699416,1075146929833914002445119207641094037806613501774452595784897530029645146427204971522986213003436283242667,1034939118742665313884202096897536421729424236092240759118147890961042617526205350674885093550,8478221260739914251339387001172155754413565531960154291105142588682770113674506204167729007667375,981964246628804742033307881675858179594190561034053595858685625033156412879975282500167641265,8478221260739914251314054058263955449058855960143203507639646868389453909479137669572183837485235,69453588567981377546683205071518842639730563712614034992390559252341826133911998180542863682064984245,60127351070439651250991029225617867782340686569722317121012427554059526271115164150546938211331692771150393354422,895967350459689665600523595432449119663356381812986195395210097986404142298902081348370162104411885775031,40242806535669791468534312994351288,492563259969041623048118511416261755094487092136202697198172397364546719204616134019946934223874209028693779294562490,492563259969041623048118511416261755094482568786712701730321294406161961157372193214030441235565074802971625169987771,492563259969041623048118511416261755094487092136202700489984981029088298652325480180818525490607041792744902409431228,573444107586085861766989824553263110456995031501550283974428889385606051851731685029393054762240873441471,60127351070439651250991016294849470706072316838987707335923574350361797075446313920745870381493233009925831108800,7339764534965777740599489293804867030102010049923900410688828314774775327686402219284922924426605698845092033,1366734840804053956537292051786639048026306,69453588567981377546683205071518842639733175085024650298529624266028070343029083716884766107073882308,4753995642296253656997729052871,568963797548903444862428815940454383569224488015700471742312964329858093887549804744146348763074460231880,5659071313056983831223479762338427331817164068457078566120102443095387650802323579197993506026430076118673498714767730889,5659071313056983831223479762338427331817164068457078566120102844829898715549892464688516591317080706669421944412976556235,3046582858290833440565916150467388908260655808367624162088272607453349835580248241222233140781930598390718177294726310092,460481096052002629587086150090540247433496596608640636467236996206665532549326,5124762871107304176038280581084651594262878410749234161186552086394091664741367497471799003267858221834838208361351194832,337644682622688423273093164504631355601,492563259969041623048118511416261755094487092136202697197971530109014345420173388758404288898558933654470930190149843,568963797548903444862428815940454383569224488015700444800991781771993698909586635428004045720921485453525,568963797548903444862428815940454383569224488015700444800991781771993698990736080883239293501106192230614,131243521708245434812425216658453943263952056514910507572349650507783054502098116440875928663317653719,138898899244985976547728974453365725912094302088048132505092300355164398403453073969799640075324205272,568963797548927890291401830629518097062873171000449720855610944631023250328361230941589832841700741064921,2814864261346811340001456716493312160278746,343611360027686931152521571837562431707,8578357880239132985905971322943145471769098911800687992607212699977695314129696966349771440761052,568964344695389652982646557432452638929441179313231396315250682584546127166199129257128147151450619881694,8807603649199690563447909375132483298692334869514579065851960334180270849909345332520541535616401030495971551,388075961733464935182215425,4852118226154824896956005021087486121089131008197946218360521795910946333669629591366752418417037634345702203171492964617,11285489353472046237727025467569829245357664522,8478221260739914251314054058263965322488155077802088694335836337549684101047323317930656576678155,1047162827177569240103929313247428646218863255649811725611471450760523034698010239476862920972,10714344916159557297326410640292487584427632312639910426205225035137023594666050275404584157554958,568963797548903444862428815940454383569224488015700471742312964329858093887529992865748306732326282438930,135618023157807479528903316881065641740574559515861436302817889455449196436609482772280024536394606867,4660955911744632037233840598501474310489582256167477962153156444143174950121810523789246679339268900791626004,4697654129345215359223824290313054242167696819039766569916206245705277004821520299432634295145915274292734229,38483182627596004222761568586244569994612948553592323383527246821599747537152352320735506092460011004969013586198,568964344695389652982646557434262000751724021440462568436294405082433888151634121681811669454616296270103,38483182632078228237778483938394999330833341004497553031372176376221690974305371259070126825764905818385352337688,38182550829014213366999733361342824087940390763205272663103862916051933347251001728981093869531153559544964163866,4697654129345215359223824290253765977938531778092673862053060332982968018222140268365355228051136240968378651,568964344695422252520914872904759783423081306455087479420713796165341332056784907645223817164199255189788,69453588600580915815080203153989171852690683929284222972656332542195172832985150648560070527891384605,8478221260739914251314054058371824855211445491453262614314105548450292471567873210813431200983326,4660951431708335000429666502508965324773547031991197302401351102479031709226622721153554807763016120906393887,4697654129345215359223824290290820351009742177384419586028680560896356836569425414816276646198490462240745760,573444107586085859280251988556367917228824678938567968931342928742975381976995647155326515289674362235169,38483182627596004222761568586062415143191941700247595395590379699997611458875139836633754577905482702469837465890,38483182627598191940741679764299051286914849254931479386975548285223181634964754721607306002614334860299732101411,4697654129345215359223824290268588269986605412703154022818874639097559132259045945931104760165784593337788708,38483182627596004222761568586123108718353862004522584384032443355975689081679469082296979297510463701526689982757,69453655358323932248858222343712128287929075949204332380312003204268414561878558862395806345351768358,82973973315665688609880000189876222290745486848204177903696384981527764074246705634985360843850886412374408014120,719027515827643132966485655267541469525042494710957229761099524343810138899218216302101133036726293473578,4660951429520617020313016860184202310199087005824618043794750495741592254897675301609642298177842903204866347,719027515827643132966485736793316795266262096774131776805104505570445983779394812519637342139795424520497,5890273409660052545261450488011001551522355478450136309118872509293325698922463589270085371759080164498188781,40988708277047763642067328403629994170780396990218994450096277219181797511341676491753241535295446484358200977886033643416063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10227748388353610579250377321055903230796489095040209124908300157773028318833762408175625368004748275516616721477276150339308662999137039234171576485451198178403569683602622577690682244433548847369472685142933790421026678501881476201021350163396191216598351396537985039029135717097587284000823981275600589717039963639169853613874882932916920943388890207027369455167085754337099046362669862084437609331250588831893001729816267185937597885319991657302272271134908835005638463914677333073728761500385531434831024273792419886685695041487327986005224959744097495957725089322661223846224213812738955142996886109875083601307912370115337799412740712993317231766919828620916757599085983778798887743410894837661048311806623899142114831707415612816115203033912675424743917252534921526109929145561454922312710266472283065831294008701043417649605677944552874843400805331117120557976274751720541640915250514294750653918524339223647549815272835560545092125204214534485944566690364499348966653224800116332604295910637075167684767242760603785882693644734747122894158055367565732598931004412163354764564478576177909028701961879054864327442585890392384673348427559823739157167981292867048276959235814850439295702179937252955450149666844686949838022878844351225631834778863125654144993413822397121295910665409469958200370079951071264799033374716511249483309425579952738892525191578342605340065772343201771173928534687032262429374371692598238154766847564246080773345283808057055652729222180092621936830202797184266175828981269910543455228303538763991674434528893668106350291322859166274111109747890374308517419952994295414859977141587038871841490851585550215931532120339246131718295484222706348918909089795470791159551854847545735491326121580247301668244252636082127774648538663668354304161334957578450946096352180566435187202081117638707696745563449492126465873521058774253439973632632552342201176139810671891034708346178640548737402136325014137605503224961429852699794153658762226363812821387389056425352414235031672754510171342345033981539934658524221299199741039325109310936518182906044221978806338464504532921601106797575681474002129768309397860626730212773835325472616194377976214616530326342659829288305605556298898815734378238587007174550565179413212657442958852751511896369604816770547731201809313146445312707822553588205560962935280574026273016391002964204837449928489427504140669931530855356996059092352681466502996080663210304845593190843626589557370908103739154381010088517395489769214148967070123240490456513983521323641157973336328205729099578113423677062201593998281206680909739360373015174644018917025822324688609322949966802361851201185449797124172863939108512558674788622081072273620164849083369559727508908942053524470314779050157362696017759806830617951461875118192436551708712232130564329623755906164357220139904836493294982331013109676102602045130752372706212471132214136676508003848596573123413749989139500378136856233529249596773426918588761755375802802737651713406210507762964310365642756959454958431455959236803877236313549803775271806003650108942286760850815568401633615571759108743141900654596992979323205423548833433230772947776892260840600387591620)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1307903432148383459146290361363829050833451210039051565692897428277883841067717337868337785483,568963797548903444862428815940454383569224488015700444800991781771993699720902826614699428763207238527628,2057527697599922460680822649706963244357260024494777451439881446150024712552759145579575093905,69453588600580915815080203153326482854019303665359207671117741863998021148927440471336812358175664813,8807603649199423508030416548943977453610155696438278084357757618710634935431436327008915410522432503059426017,4660951429520617020313016860184202310199087005824618043809724676276172382131460937488179438907497814723504908,329669314608361218967845431165408783130,685879352870102036683362572277950941478611012704177036115195068336739763946626886809923430987205607990914564181044004,1340496007769735236526585492378379101410274704337706545703075675467553941863930725167272143808,4660951429520617020313016860184202310199087005824618043794750495741641258882312102671800878931257563386325954,8478221260739914251310435555583158724104458898171741117193690861429491203941640161313183915682758,8807603649199423508030417095430777367149737946363143441082120398218404432379276916116518686287437903251483591,69453588584284628004404332555692968546805965874925249534528306657290509964587663036119035237560855496,4697654129345215359223823622394614509134934322304655441859381107121731398304229710442795182670828326227127259,568964344695389652982646557432452638929449407237948672839439860089819305423489933142510262104105072831452,568964344695389652982646475906677313188221577250056849271245701379690348260132028676310684791708502305783,22534662389383016551152485481244557136674342313359599368221644035547231583895574921435632517168697021564850784214844879948602556582833151]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 48682750421730500601583776789354317598965870329970110675653935419179441773251780733782810606967874404633768886385010641744227588905811685315783844767592614104227002962228342508951901712265684496488378232263158495190108576886377620572174695072718669311993908917493028774912939610915033639895612172389426296400590420177854685269959083460396956397241852939125399688020089694290001661322662237098290104162850930742307458248017781289193905767756185334870506097630134933655288184355528085624134759368155208377120950332572282641247230703323240788451153143856914856142132395120196615206926700623055167558634079553331786923443021929866464089731189447682843259944401552216724218329196796547232677146320661428881631765684659302607874999241597473253979551104855025829167868522808554677132151844230069273679903492328857110487607560554637482617394260283699381870927151493347017645121858600765128906895364632319377528530975054514959114833223027763607925921184988468579257981796854705589944772259732588936287488715466687685660957393961483139089270019690041269855525127031115881608343015838321872006997237976089657802963724460040427473563459867958593225021411804676283886565773635130445327357914612387453505965135711497183850294444105609455471541867392855079339908197826706591954432593721398534747935833663791237200855948092758024190181271686049071172620144170326128380655270751518773481154554492135949536812173167571757618363377362382884271136297673000859844480658660214358735877874320852767839708369432057333696275149238583557498827266696377910639887063182246091013672097350584104717406407119739931915922029164827331473481020971300898863198545972326088536017869268076981386302901538316492601805581320096747763321589286153531063245677395147769972318310342992150233788188750537166076135328202091642797613462527653955850026236650064209566364879094413742006140804940419667371858405123656236341440903080413746867415830785819666852862711708704539677902458616678517699878600666506939868054726114983461853393012984768687806332508039672111755196501069313661036485413726729997731356166739044288615676933397506675015996860904626301845562837085154994488887939644612325614009792567605033129394301943357438139043598181823107504638143830196304811618378780443335928522616824010739725280631938732723372992362384552094420265008357485720659648018724757165475466234036962027350730541048739581755874887838959453744684139380472168413914376299037935596304204364230051425275339153783664787568874652202995110564374862648074947060908834806349326953342156054685986288107718020800961838256633272700440635001588653764979198527009128280310497599739504972432710222142562130831876745651312525484171747096894172274921967665427003165503744316906213299985834312005560434733417000790679884704051745380521050991762396338753841415128046010330357562217622518212282918876335125454618471002042679402278525790721691573074979098604246181731340689917858388359901625807618580420)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [312791155594311392868219118861840587513349414990828050930249986349635450145936690235720310259044600304114615688735956,492563259969041623048118507342189802440348067707917647402005835603270108093222948636175132826828257384821712662670549,8807608129509460690444832490163511098345408264010571204832532615628223083052546600124231255962664569200028886,69453588584284628125835970562731777950679873097256137816375313900147494438825867914702066685336202455,69453588584285623500809624720664490309974381797755928719579473240134695836209307885785198704040455384,8478221260739914251339387663739805046307689125696717069699586023989231442031615499770054492400857,8478221260739914251339383577784621658218831945948570554302008917293273043487492130112934179351770,69453588567981377546764732655543811496734289040448223251726658956554115998141477059189102775216745691,38182514110632894630404234118628985325151031220098387378929114687533340879618547230857918125938408298319790058716,4660951429520617020313016860184202310199087005824618043809724676811406611750112271572408790779495305936219357,568963797548903444862428815940454383569226134122884085460441033356388522380847001032605677074752743779550,138898899244981997111905223568541271855437005240176850583136349686015569747970070163151401408591408351,38182514110632894630404234118628985325150920751715272822890738742830323142205470450551913630693172237635208457440,79967838809712994360201348376343531310397438512236299575934716528514251183575165662082038446112537681262060612833,4660951429520617020313016860184202310199100490734666428091934773158432056975884887956190851684098578583760098,568963797548903444862428815940454383569224488015700444799163878874712067328919911712448945575345166331107,4697654129345215359223824290268588269655146345112459436550434959397598557435808297972501906582643192721681636,1137860329527738857577494491634136305742917406553811588801567675967074184879410449088456122337185925016805,38182514110632894630404234118628985325150920751715271014840227692305817276321994589502532948822131958222887693542,568963797548903444862428815940454383569224488015700471742312964329858093887629032906660703192454445247719,568963797548903444862428815940454383569224488015700444799163878874712067896886801736581415699063360302312,4660951431708335000429666502523787616821620671538191135130783535058530370935579913667511936778404063321631977,4660951429520617020313016860184202310199087005824618043809724676811422947297809859211272662161449988246318315,4660951429520617020313016860184202310199087005824618264513027803790197505128025053983827215972045141103979756,9706655106667531540581856457734372387834632258648181416102275132164332310380380726109539598222040761125416173,4660951429520617020313016860184202310199087005824618264513027803790197505127538187021656747334490614336171247,8807608129509460690444832490119016175049728581166621240691852262850280175606636667729466695125677630048808176,75759287204082110081217729935105294088789659975870923616444570305395138132961480159988727513899852461706594856177,568963797548903444862428815940454383569224488015700471742312964389751779042305843150163848843106996825330,1137859782614900675447279744916981527192426089521234591519519596151250463239686604590626827115204435881204,1110982845708758872300775971913210999399702933695975280820105028600496077067459343893975032813436711054581,641552095899158247569548525864581841249279655918017268833547918610876267779666729173425413370469865329370303203224822,4660951431708335037099797403588976484583754126079390388554321424941397083799328606698912235812436903628745975,69453588567981377546683205070856247994290098634729058203022934432948250386552834839547788327118810360,4660951429520617020313016860184202310199100490734666428118876094340989921370051663677665942186477831405546746,315254232085266469053586715219498278944706687053260137087703475026763964979821680213315418195623984319118860701773051,8403947892785170921986912496381516942520575342452810109337116669317830184090645679407284341107653881932918012,1137860329527738856084674849932184029484642724763369004388030187865190372609794949982067377318308780027133,4660951429520617020313016860184202310199087005824618264513027803790197505127781585840420881662620180544597246,625581405164461359577532905580829635459679696067867467684410132283099748931039690640065946664941554305707527528099071,9321351819491236709050132401277901781467065385517393039463495544925131212756808431066719745005107242795642112,8478221260739914251316767935355455047389120425032998484701691617207489265145750356523324239097089,8807608129509460690444832490096806710552619756783816659603988062842917496275309311591722355335018170837740802,1137859782614925119878995758750016196400979258814064214359774605224221900836361083535299574153740732706051,4660951429520617020313016860184202310199087005824618043794750495741641255558998694578869402243402340279364868,568963797548903444862428815940454383569224488015700471742312964329858093887678562598080772489687448268037,4660951429520617020313016860184202310199087005824618043809724676276172388112824619618510064228660328697801990,4660951429520617020313016860184202310199087005824618264513027804191649037638317937321219788611755123140570375,568963797548903444864311035828505936567028400569854035352569447107769931593980472908220561321535605943560,4660951429520617020313016860184202310199087005824618043809724676811406611749949784509776350479769450166988041,8478221260739914251314054941808837217737185602999346493316873277529059481588622557857083652418826,69453588567981377546764730846181989213892161809276102208004161068793130563149052375666799609540357388,76360514105272211220683451775855209823453050044927326717081208082705254601073197825059367779048842674334838402317,4660951429520783902469729414516862879925756213753202496586775972303883065833151603566561046828876727637355790,69453588567981377546764730846181989222120086526552626397181666341971387853952937757781752263993306383,1110983392621605205557985542559934943883303942134621400662947027711943947603519683930525555705367735938417,568963797548903444862428815940454383569224488015700444800991781771993698990666756241039312205711304404339,4660951429520617020313016860184202310199087005824618043809724676276172388113635955627618458460110423494602146,1633829188361901232949241671509329556601686153025601365794679900174584849029851210857681366457,4660951429520617020313016860184202310199087005824618043809724676276172382131460937488179439033620594522435002,4660951429520617020313016860184202310199087005824618043809724676276172388113717164499032610850175629561802173,4660951429520617020313016860184202310199087005824618043809726138803660337019568141647417817531120938234523070,330047522103732358644608448,9112354639218874735530145575494029913101314131643062912457064808160797528067394338731520275099130,5009569941119865084802895264155698333083267160831541674687695017002811555076241487581161559304720211008138747,9112354639218874735530145575494029913101314131643062912457064808160797528067394338731520275099133,5009569941119865084802895264155698333083267160831541674687695017002811555076971733567145382448497929614372351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 211073251506126837378021293810826228228961909805130222711660738139920509223224995731656820164603117906940455344660148274087134421173358566851153892144553141670033468595892848353398030317768304854515968435320518931751994416322712692102510039170511949758971386096478093504551554445472608154613206730977895198574314580185549764741469143751722572048906579566785833543027406951752482017910288835845586001436056936574240873186252414562074347538145717522581916093183212938073933737062659909694161225080480584253661487900886884817621533234042947557277554419033916378518539393768584566533730666457717269601262828703873407699618564459910067544104525837319213246067928002077784066734348134712818579340699520691258795484521558492285316693563020665430837057156240068793407092725853075654519084887037512607923804269098217467658515789715557964341868286697855254187263706245702606516506971426055003337506953230753153029284283499713871775758432118610649966543394715107969171683051979354318482851807998776273510709969835496231643598177886794809846531716266836407146680809814923109326176433519488595201481675356631466392299234590009683260568135042220339201600899188991781801953416081560111423747676707272633392454125933092194330472774750096620664308062652325127570899237975637791075173391832614071308445187629793944395488887140575962792770881452230470880873070856044681215725655039155472821602493040845352507741259555476782054528408897681147105396140610872024367274834619019651585782498978409865778938607550074030954366083368164835072397174001280360279997025308693047155308633501751252789288424928624189253159878064448117540797780936757568677702370272044014141497924928237128784764768059397275829417517631433131393707688235759634020386541953690224314377930978183444286220901933466265817304470776062493149471807556232173332108450675830250817252424297758272272810531348176262110132259643172285550757563055869863210478427778778301618826936471365574225971580457275576838895481776367216417842413392480038422286669214687358170476139478283644630164252196963934896199835292525388693188587763313415243566789836578800622072073043237662048929847140088393647972732029548495966755907646692976969906767139559514091682626016252489492375805998066663586240446391281669000373336015576206130935896552379687103793430846818246648175089971773126751424988874562651172527313374311199563345437185642206803907493944511626031963114074182262570967106525168871105718623099619340404061601299275482842020784502417591640378651090831731299254277634831127953189359425611674999704720016694737597869100632645574865482249725113955499664029860784278669341317230260535927979869032768823133491627770874056136229139697024281403022520049847035645679420265367804256512483838638859457688943199973576743346459652760123045740164540603224635580905566722467719676458515950106629569080318772891748545166874384982992474845361038461112749351363813918743990990826809025691210259312906172034572893508062682011995970751304480264368044381741539202309634035709100824975989630123042245471946335736447996350270138805353650392957594245101495654105632294137874922527586919149172)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [371894615992583530460513845179722400273268143529993487142862931360703789546760181732501952074898118044938774868242326,38182514110632894630510164466582530990351255384617140631313476016776508610347538140197304545596282662052530597813,69453588567981377546683205071408414698182919126381435214457600887393826837703196019164795769039466422,38182514110632894630510164466582530985827905935058299963918446426123271329340133907731926988063586932267354795959,312791155594304672813139267309746770636547697468668673724578433107069352173549542609331439431981314784682798554918840,312791155594304672813139369165027032237272705143037806998655688420170529022735602011159365114156295379257515072139193,568963797548903444862428815944977733207529285234093119298761887819706984682444637966294709761136868306874,371894615992583530460513845179722400273268144965610652105349309371074346416673067521588958881954977089410321866665915,568963797548903444862428838188819553002084585400814728544028736622124203250833460863554474203501870297020,38182514110632894630510164466582530990351255384613848617862555942823276458256115725960712497488144388080311316414,38182514110632894630506090394629876851326827099564052652168050198585949507815993496804640766811874738862783836095,8478221260739914251325814192327120375156243617261930684494312446587145390416970006862256836554700,2562385146628764060036510184622255476307758760278360403756586118355916135300394425018897049981334045171352702760385621965,3683332814323746703492107225055034855334738530068383071394534161755863031012765646,8478221260739914251304102181501006838052779273975905104964266373940873108758216528685059237064657,1113222590450936674024595770861350472206594298302782879884459168694875465257948741262417338849113613119445,135891429498405355715893014913740599147420862339732275875565313028766780367732797103471569553758203872,1113222590450936674024595785676405514702906519998245056865953621519615863729819558380731103029489213485026,135891429498409335151716783891078996534733694120569965405006865771350713029553932075367309456917508068,23079885855004695703815625585248237591866045429641546100064314389523055292046360445133420271087543813488702321430386938795236238299344895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 78854957527996638647322851120589502638227163862420410574870171774300303903961032222394931834633694119306943196782873351738874811028819401563870032853848638786734705831281536181540653872286163925252093579033834525429335991076128704130877666396140983846946884468624622394460734761373516437339404160965712709458068339668167828933760013259292373382520275040144788505240725689387015100194402755170787878392950973052798340379206790147397166855419753602329123887114682639399938259274693767659430227266728507782056389474770327720935474457838094870493889307772210866705445252081012019888188192028689650216570836611799923196770426047289536117711294020073812722065784619655231897394402338115333627531163470936886401675797297879045745127217932473957222489194843054190455603684972111817704954643091352677185609785820862673326239560685898347543250688460050046992964280733821748310945447121315531217631364911889515190826282596718787601436339963285465486760557574299529211555941636970446587974132965075833956804751071158166418553275373931761853349180364313429607052118972221310943721440011073309446291061380431431487029367208816308494512985298144816788269557614473585584212521750238500118341631776428124289228262709468918524772980837133330545981578183940916808638538086461845552902725702141119142623621601683416493514133533671219622062519917335544872987347973483915794993176942885432990960926355679845402921127663549904857893682948587918882995846340568216717545518912290832388934870758253884815132026875491099546201117588609083822579047197989705802146900138583754918075098780998927170040996316618595193137307446776464086954530832496907790551136805351660915264832628169878975752537140400361652911872525135108636654054813297315625623223885008615681956895711851951257639323013949784521728429193613618755346228053418924835667225770822573098143943792750506272646672378477815717707654154355785503855682982354153078026609052260688190554299822921679386118514446902278867486024919568189762526789502839741972398234653611864594510749766144545058798232901277883136044062556239352138116562693521382510869850868974891025503713860035140647229115795445988781641400773052558372092046482362642587995361317279656487781898337105857216229330953083193414812471645241969845612375843417853018259118962832679014527946354243275032404831773071951161564525228394212250805271603010259191054407977120954387420902846830879441928855756950911486080052209888506793801605176737207694459328362070007724240459888639183581579458409215629518179635017973333369025360460523545507807466921130821157831994053278896083597553749168427861440584078457181414797116806932402512434917828074493166336666492509759046252332981230048071437184575572526170217486618624485216917170213454720166183826813535446367571090538441928232637612280247439327173394099990668537053697041805449887220304556673888523326895949977322699826190529281948027328880330780479602049765524719110823943870226416)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [568963797548903444862428815944977733207506245156987526337283087115080567933886008816100624048186363850899,8478221260739914251304102181568409997336659508302621935814531571961715332136724335570587486367893,70000501414317121494171397986581934967775506235231352552433633903179498159855021610319042650606514334,573444107586085863756586327067107270627202704806974618338875976872323381762358508640839129449345975431328,568963797815958866833471362742790784645148902792634217990766939945573344043179120553461148457143812337825,70000501414317121797728250067537027769545627702157060614251962929205093953352079251498601207298109604,8478221260740217808178799773117088678054800482265244420111858032110486248175532422207560965271717,69453588567983864284600751262637451366767067589111509710434522455308962099514985059796150719581630630,8807608129509460690444832490111605481338540344659512354360321365204662480699863324587147046775759504136057017,69453588567981377546764732655543811488506364323171699062549153683375858707337591677074150120763797703,8478221260739914251304102954739240491216282859660614108907009845864561662429603520234609705070900,315254232085266466592862830970091766364566785631313751848428090635462117184030180197929470522050374916645820951540029,3046563157287735243326310011049194613917210648283649124373757248967594155959070495735622352055352281628622592348715594068,8478221260739914251304102181581889970670234828199955443407050689983133072987304465398298788868438,8478221260739914251304102181501006835240490555997199487673698050896993316285510243956659979399540,69453588596506843862411242740923654642126644706393460957108502294570223218281891167823177675612205544,1137859782614892520340727361741079543016309437926249754259317055291695196897886209755333537429821195399663,76360477402572386522163118613302588203084585761454648891251411317756137235262325379439584793327187922685486281215]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1657653787682053640588273223170036605285405130669691803894909062898631848080204933245497269308000751436067857740606786207034485392875974679069358344349422759188957341690278726160825335409059161249993116832450719840514141757455113470744665896624341704648479265368336971440510709044091280337493964137788120063124874754109126568677484263186590919614099589835850155415631365326629121474907249359645370771018774899652811029936856733047239604729030730461171871137665219306556419088811186335046842613620440156699960013314332329348873608924862594049332423367957213918517390620931736973534691315640723099297643358490253749409440075972072240327378046641052598336489826116470734025836275755214502517392190285239293476269991634356292217868997915599905545936504445479760856170624723661005541764693027165854421610601233021750902865292960878173489985189693331465107322462403938559776399473184959035419145676860137064462745629022109592044737137986095007972652202521362161419195245313348551768407968956423391330271096933931935260678863803698119568335815396655178342938879118598039150740970876379950641781647961771777649950919767618222173825455612446894419111384352509851556863108974210318773705923814764929502221831273580238608089641255279973961402242242555302967179521179850640776776064314102272038321209095260581087073985507287648468703178782129795230756725858376588503190499753258075439778137858763389858633889318760488905677755916629805566132714080025051259804491806856538808280010028583917233541983985793718344982185946824528719557257005850541485615918289774245616515625477357122822006893124400435964668911998619389277424909092414976527819055720775255677227175865583216634713445755193914035033930390557402819997401924447046628348587616494163054192409989190802098631685583015973717696140187941266396082873205016791975999823303761128565047730995309443013264967885094841115420153139019596412458991024220638054899302846557137392827077018554024674731221162633376841482865362888914067682743411586881798526803277589290382154474537218014396366832521069934472188247375418547926586870567377741417145851386348015694323182647022625070624633150376655810827785949584812608389857544974532837116682245457168921909524364637881513644751791426196057638682259848266776575330878775328578406202676212283716707022434733535882421969825980912716811882726301258404589628351146266882533457370995498026151721317605247569887269617687518570327034161422833808893886222501608121179832590280485787108711958809403098331585764650661771682440783953081658585092315531835718307043197227065597342519226455869066776192631445556187894974302639044397258827185856885990638880238736279936253706495008226288598684928932178279504169947782977742000079088740468302585827162138145375613861881422569183468354273768539738480108883240628602543393311322492744686122731002339282093727969304439899551238747523581563652770187657352270279335980892280233485447582483929151370306088524120051179275829708)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341643391761948229405008271438408501305520492784495259792371046619655172498596672213]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 214 s17 12800 (Replay.Compact.unpack 214 12800 1507251369629136111885904030658438671217576187481278865752925410145169469286035843507450743829666147689040351650849946111123502477229730815927263105852408934395513324388191475838749875493308268911842400818331120255870772999281924045572008331142809058854432405712741631950366656372055930577323122872805461455531587165748290609307881227670475777700597176915691402040967622274706894909105476775659960018873221929033936867647883868274737767721059164110804168894926388817078481267099905026079472488800681074136986390768930154673495750418565179677937243893759679885127075330965336706395938246434135990520704542571700581040695976151492237961734299044711445123993257816946689994385481958797164700410298173076535401279659023967145482139385822323327952304731389871043438959506141907345905848887212711505900720112618045846643588458709841647615620422906353664881388453907017889763540328272995375555290523187697206420388981953685752185360337523567176545873851651928489730860127685150812822832096357483121675137762925759792153458179001365161491567744048711023354931778689399753404302608833697169958978264847472981754199986863120507769258481006185642844035193997193537371362971809984728530253764812287223737129220613174967589382528747452)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059061724203403051046030207077271782829382971185227055080801906274336776 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13013
  rw [show get s18 13013 = 32570059061724203403051046030207077271782829382971185227055080801906274336776 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059061724203403051046030207077271782829382971185227055080801906274336776)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059061724203403051046030207077271782829382971185227055080801906274336776 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059061724203403051046030207077271782829382971185227055080801906274336776 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b56,b61,b62,b63,b65,b76,b77,b86,b91,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b56 b61 b62 b63 b65 b76 b77 b86 b91 b112 b113 b120 b125 b127
