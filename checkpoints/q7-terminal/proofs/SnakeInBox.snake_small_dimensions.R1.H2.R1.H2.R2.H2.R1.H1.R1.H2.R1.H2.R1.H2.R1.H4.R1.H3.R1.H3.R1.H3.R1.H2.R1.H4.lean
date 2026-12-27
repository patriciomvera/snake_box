import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 9346855575561))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29138736029701) (leaf 46730922074117))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982382211090) (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 688339999733990172990170652690))))) (.fork (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 35737953378329) (leaf 85218258296859)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888236565) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111044505613) (leaf 95115071070253))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4309293))) (.fork (leaf 25841409253391) (.fork (leaf 34637770711055) (leaf 96210421866511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4309295) (leaf 4358447))))) (.fork (.fork (.fork (leaf 4374831) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 98414008639539)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 34638441930775) (.fork (leaf 65425170178103) (leaf 34638307680295))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100609542250547) (leaf 35738356228151)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529286403885239697432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 772530199529254877038446444568) (leaf 772530199529286403885239795736)) (.fork (leaf 4227385) (.fork (leaf 4325689) (leaf 4358457)))) (.fork (.fork (leaf 4374841) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 34638576148527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4391239) (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 52232104501263)))) (.fork (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4391247) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750412305) (leaf 53331750363153))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))) (.fork (.fork (leaf 4391251) (.fork (leaf 51132995624981) (leaf 64327672045637))) (.fork (leaf 51132995510293) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348809) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057693)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 70925010329689) (.fork (leaf 53332690018337) (leaf 53332689952801)))) (.fork (.fork (leaf 70925010329633) (leaf 53332555800609)) (.fork (leaf 70925010313249) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4227429)))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876711) (leaf 56631493189671))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410734484999266664488) (leaf 4276585)))) (.fork (.fork (leaf 59930565173323) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (leaf 67627146567755) (.fork (leaf 68726792478765) (leaf 68726792429613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4260207)))) (.fork (.fork (leaf 4358511) (leaf 4334095)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 67627952005219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 926053502972490749277473914934))) (.fork (leaf 4358519) (.fork (leaf 4301323) (leaf 69827377979507))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 69827243729007) (leaf 4235779)) (.fork (leaf 70927023841377) (.fork (leaf 70927023611969) (leaf 70926889525313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 78624276406403))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4571527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 970605443289473469417939566600))) (.fork (leaf 88520954880137) (.fork (leaf 4456841) (leaf 4505993))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4571535))) (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 119307817394327) (leaf 119307280507017)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119307817394313) (leaf 119309428072601))) (.fork (leaf 119307817394201) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 106115288539289) (leaf 136903761797273)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 88521357598865) (leaf 106113677910169))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677910161) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 128105521160359)))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303738880045) (leaf 105015105904807)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 99517816152117) (.fork (leaf 134702322573461) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 106115288719541) (leaf 101717107974297)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (.fork (leaf 105015911276699) (leaf 106115557187757))) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139101174472877) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973))) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 1124119076506712518494186946630))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587981) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 132505178595533))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595473)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 134705007206611) (leaf 134704470319301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134704470319253) (leaf 121510599237781)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 134704469811285)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4424149))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4587989) (.fork (leaf 135804116164759) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 4473303))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 140202699612375) (leaf 140202699612367))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 4563499) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 135805324288227)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 136905372803303)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483601589))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 140204444672243))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995245751) (leaf 140204310192311)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (leaf 140204713140443)) (.fork (leaf 140204713140411) (.fork (leaf 140204713140347) (leaf 140204578857179))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310388927) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4588031) (.fork (leaf 141304358969585) (leaf 141304358969537))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141303956250817)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1335331) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 16 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 99515533533201) (.fork (leaf 117107719839761) (leaf 137998441078801)))) (.fork (.fork (leaf 98418035154991) (leaf 99517815234611)) (.fork (leaf 118209513185331) (.fork (leaf 138000991215671) (leaf 138003138699351)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640))))) :=
  ⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 16 1 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 9664225296))))) :=
  ⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12886106176) (leaf 13691412556))))) :=
  ⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (leaf 12886237248) (.fork (leaf 13691543628) (leaf 13825064995))))) :=
  ⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 105564391079976)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))))) :=
  ⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 112162266251316))))) :=
  ⟨⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 113263388508236)))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 117661971955796)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) :=
  ⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) :=
  ⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23019520016) (leaf 23690608656)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864)))) (.fork (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 29461970960))) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 31609454608))))) :=
  ⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2482323) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3350675) (leaf 3481747))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 62 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579))) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211))))) :=
  ⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482339) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))) (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 47 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322096168) (.fork (leaf 19932708904) (leaf 20738015272)))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 23690805288) (.fork (leaf 26912030760) (leaf 27448901672))))) :=
  ⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925296680) (leaf 29462167592)) (.fork (leaf 30133256232) (.fork (leaf 30938562600) (leaf 31609651240)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800))) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29462216750)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484))))) :=
  ⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 28925394996) (leaf 29462265908))) (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 31609749556))))) :=
  ⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 26 1 (by decide))⟩⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22483042368))))) :=
  ⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 29328146496) (.fork (leaf 29462364224) (leaf 30133452864))) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31609847872))))) :=
  ⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667))) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20738310220))))) :=
  ⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 22483140684) (.fork (leaf 23020011596) (leaf 23691100236)))) (.fork (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812))))) :=
  ⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩,⟨(endpointC h 37 0 38 0 (by decide)),⟨(endpointC h 37 0 42 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 61 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 31609946188) (.fork (leaf 33354776652) (leaf 33891647564)))) (.fork (.fork (leaf 34294300748) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974))))) :=
  ⟨⟨⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 42 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080503886) (leaf 23691116622)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830)))) (.fork (.fork (leaf 29328261198) (.fork (leaf 29462478926) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 33891663950))))) :=
  ⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34294317134) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 23691165780) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196))))) :=
  ⟨⟨⟨(endpointC h 38 0 62 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 23691182166)))) (.fork (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 28925673558))) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33354858582))))) :=
  ⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 9346855575561)))))) (.fork (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29138736029701) (leaf 46730922074117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982382211090) (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 688339999733990172990170652690))))) (.fork (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 35737953378329) (leaf 85218258296859)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))))) (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4309293))) (.fork (leaf 25841409253391) (.fork (leaf 34637770711055) (leaf 96210421866511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4309295) (leaf 4358447))))) (.fork (.fork (.fork (leaf 4374831) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 98414008639539)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 34638441930775) (.fork (leaf 65425170178103) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 100609542250547) (leaf 35738356228151)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529286403885239697432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 772530199529254877038446444568) (leaf 772530199529286403885239795736)) (.fork (leaf 4227385) (.fork (leaf 4325689) (leaf 4358457)))) (.fork (.fork (leaf 4374841) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 34638576148527)))))) (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4391239) (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 52232104501263)))) (.fork (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4391247) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750412305) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))) (.fork (.fork (leaf 4391251) (.fork (leaf 51132995624981) (leaf 64327672045637))) (.fork (leaf 51132995510293) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (leaf 50033349713947) (.fork (leaf 67626072694811) (leaf 67626072629275)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057693)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 70925010329689) (.fork (leaf 53332690018337) (leaf 53332689952801)))) (.fork (.fork (leaf 70925010329633) (leaf 53332555800609)) (.fork (leaf 70925010313249) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (.fork (leaf 124802288099427) (leaf 124801751244899)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4227429)))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410734484999266664488) (leaf 4276585)))) (.fork (.fork (leaf 59930565173323) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (leaf 67627146567755) (.fork (leaf 68726792478765) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4260207)))) (.fork (.fork (leaf 4358511) (leaf 4334095)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 926053502972490749277473914934))) (.fork (leaf 4358519) (.fork (leaf 4301323) (leaf 69827377979507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 69827243729007) (leaf 4235779)) (.fork (leaf 70927023841377) (.fork (leaf 70927023611969) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4571527))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 970605443289473469417939566600))) (.fork (leaf 88520954880137) (.fork (leaf 4456841) (leaf 4505993)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4571535))) (.fork (leaf 114909770817673) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))))) (.fork (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))))) (.fork (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 119307817394327) (leaf 119307280507017)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119307817394313) (leaf 119309428072601))) (.fork (leaf 119307817394201) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))) (.fork (.fork (leaf 106115288539289) (leaf 136903761797273)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))))) (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 88521357598865) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007))))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 128105521160359)))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))))) (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 105015105904807)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 99517816152117) (.fork (leaf 134702322573461) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 106115288719541) (leaf 101717107974297)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (.fork (leaf 105015911276699) (leaf 106115557187757))) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973))) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 1124119076506712518494186946630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) (.fork (.fork (.fork (.fork (leaf 4587981) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595473)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 134705007206611) (leaf 134704470319301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470319253) (leaf 121510599237781)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 134704469811285)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4587989) (.fork (leaf 135804116164759) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 140202699612375) (leaf 140202699612367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 4563499) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 135805324288227)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 140204444672243))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995245751) (leaf 140204310192311)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140467)))) (.fork (.fork (leaf 140204713140459) (leaf 140204713140443)) (.fork (leaf 140204713140411) (.fork (leaf 140204713140347) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310388927) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4588031) (.fork (leaf 141304358969585) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141303956250817)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 99515533533201) (.fork (leaf 117107719839761) (leaf 137998441078801)))) (.fork (.fork (leaf 98418035154991) (leaf 99517815234611)) (.fork (leaf 118209513185331) (.fork (leaf 138000991215671) (leaf 138003138699351)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 9664225296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12886106176) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12885426211))) (.fork (leaf 12886237248) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 105564391079976)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 112162266251316)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 113263388508236)))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))) (.fork (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 19932512272) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 23019520016) (leaf 23690608656)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864)))) (.fork (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 29461970960))) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 31609454608)))))) (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2482323) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3350675) (leaf 3481747))))) (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579))) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482339) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 2891939) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))) (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))))) (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322096168) (.fork (leaf 19932708904) (leaf 20738015272)))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 23690805288) (.fork (leaf 26912030760) (leaf 27448901672))))) (.fork (.fork (.fork (leaf 28925296680) (leaf 29462167592)) (.fork (leaf 30133256232) (.fork (leaf 30938562600) (leaf 31609651240)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800))) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29462216750)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 28925394996) (leaf 29462265908))) (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 31609749556)))))) (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 19932905536)))) (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22483042368))))) (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 29328146496) (.fork (leaf 29462364224) (leaf 30133452864))) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31609847872)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667))) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20738310220))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 22483140684) (.fork (leaf 23020011596) (leaf 23691100236)))) (.fork (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 31609946188) (.fork (leaf 33354776652) (leaf 33891647564)))) (.fork (.fork (leaf 34294300748) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 23691116622)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830)))) (.fork (.fork (leaf 29328261198) (.fork (leaf 29462478926) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 34294317134) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 23691165780) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 23691182166)))) (.fork (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 28925673558))) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 33354858582))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,43893531317140859200334999466348546,62721974620447916003339,329669314667782341886561420658827857932,1862084285640941804983915515920,19959713518988996835090832587165715,334986226650931677965469319433167835160,15659842670925289361162544214577178,20771574467875787060727238515757084,19554312888324648241630495588716582,43974660955555465882030788471492647,204715715923834479875035254791665913898,2795589178279578608743152335584827031729545696354209435694,43567507215594198805125342282715184,42512821916204311943080085215842353,30402882453412891824178,180786690887057399296261342489443831860,180786690887057399296261375476134842428,4536095224758256227553485590589,32886730854116157514563312765433374896712696565825,4496476306026850073976747790402,329669314529127012267222960764056244294,24502874215652748996693369538678899,281815159094122286975633414628268478594,334986226591506927531424742891830644867,170160738001191720624795248080247591045,763346335414516620121257142048507237121748749698633863,1481024515603040531271712612258191841169544,36348613619248819020206102291976332,180781498580256658232740009300354928783,43567269502090665129625028923592849,1355845137446244631239427649645437260959901,252573765581478272060221599536183152799,17525824332698954829484502415052963,196739373710084838569004015051107209380,180786691055417244786286724495748370598,143572283387420077274761663656783253674,3169205089899514502266808701099,281811994949073091083036218040371122348,145237708973,110339657903,281815159004971260743622292214492958897,147387617458,42269670743487100654289191162679478,149531234487,129667010744,139865002169,3347527697054309484932488564922,129667797180,146311647421,146312695998,281811264772426257750606996552715342016,42918648374063510722972253082226884,1484759985806680735895459857299617038740705919328587975,2991094064391856910206391095497,26854801702185222375792807223038155,28337441763843861024973,2341300881777161219535163002824500014649550,329668097554835392535778668967513034982,2206991148294064896001969964121238533673771585601999573230,162180745131974368052331511499049046259,40648345780556591932503439260586229,3437806271727450704649131466222891072796663363242260665728938369388790,329669314667782341886561352488838500599,3169281252668872079474821173496,6253333179715720097581512037521606908918115814671087603965,289791906223162394432705172794662064382,196739374274607258476056057037340283135,25962752021863400093065534578921730,25962752094399687139706233443356931,212692057335377215059369014069516308741,20690524005632652321436197424140556,36348613611995264012430942070116623,59462960964755581955645644758873348912029441834539854537691416,19229546761166655046053559698624802,24015492156778941693797094019338532,196739374185455023761037313553412002086,24016036828635119678110564402598215,35569087906695841452413,28162508977991276932705241253540241511542209822354122148696660290628391357,169496772565011004988657949508204433888,28162508977991276932603471779277160083187473534555172855047448911897072104,334986226650931676194581820187061522928,745358900444479041578274002046122117830588753001615868,526612685598983676679387192443759768732018737526815370645745963519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 20406610859261135354486169764243360286650773891742426480717607934810607970491528644323479405932375576779930193341832341796745369698645359391708964823190894987481021472301375909771252672411567701887261231636224496342903493745323524041361297804820791563719865366949609172504806602517000945694210839725065377871280976955024357592589487786443244831582924175692697723074217706570357344556759483098376548331171005465543958423385325036125468763082867047179843162628831667434441391955809720072969096749646534474993653318456889927843842926648408688213083017913960663251424704007140082153582130064547277291076159512189217005530015619107861185468778381417441306374659883815526055851857977612880976022365747880592068180058153649289053599028863008042240668577591507772350153481219738661828454572402442662053874800938502179483590644410201013459062139223509092472897328232724775188178874418334112686606527166237967924691308374572591206143800863254393342127475655551822634854434671726981776880179925584635808092743108985029511660481046482428404827584093621437684625247792435380920316289063854221002384283065356436226780733236122559298510022814035745962871298525603195936984275667938120200558360117673122582876429299674728629703556691702090508431179778557632629832034626804292608935501274765659740580912282769213128871015538341036226965350844785196432870831040702973248075147044149288848276179807467845809018757757540051156119065057833692228638028575816698141949311629676596463889124114011926167514300327431181489798018446400738416872849465813893306644511485582421596234120348912542563557323951848587703241844814048137312521570086201621699103368100115969710507097896551977492426431940693747165059023650545286850079109201892486686413057242166271481570706324240450142071013244691314546043092181695057102815978687222867757691960853345646412721740655870805202348063287255707643433144596032807167166448941437248404058219150025295191629867877608300420822470252672178076507965153415727368936474814270029561409032432119261147423815432608641326440291072561574291328121651313549551797178895466382319561864283213966848851382895868675988673129274664477482627406567348725968232083006676467839731514063197608266352642882448699876135208592595074820074946027411931177634202927881304890163620604169769142846876724235893699979393096510713412051762194089504480593030303440173030916312055933353204571793827141419313678074158496739443154778928459385805625937658464720734723483814402722068733084159625938967808854216394081967372301251043574615085316237385643157176425600726809282762242240412840625954425218896472480931664463765195031016450590833804164413219539030105296312499491978632322269457839457871262738779172646244037902824562063945199080536452576085924193177153955322178844195549529289135815455652192044508085075527150169188691307842030979936259165800491607025659835994957111135325607795886445027194678643239453289275830418249055433625524189408338720724597389838684567433972361139495389372650132440178620779717815094792267662089007015945671952352022819306671399473691503102414979509639653691668282623959314078166383208597741651741912221160976352801224231735307835545817697352596169800428710367827591982)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264525765547754731697400451627,43162096766047774152942870219264578,271180036964453118732863071963556090435,24990355211791360284353322327609972,2341300877964058310528334680080217579885200,43242750948432238402841872903017138,144701559611,40242836255903469238386607994999682,3149471794041146863022618121091,4199373111202938668743448073092,34401432955729768821830085427598214,1646051901543203857467833743719661141170307743248120032686778318726030239167963300019063886727,1768274060123273023550443618961700760279503753820161797723820658711989453183778580073689813896,203918009431056846985236227156414892190988885485491443604820884490309912357417034645410697,191982251757221967573507013708178969320823461105633524148065112860276362817744409615307658,1898644362608680133071624143072562934331649452457513960023965912227491813936831488458661204875,37889938074459964754846613085688718,285803329829594543882776625237187826575,297767842154862020708585894520412967827,25962722349988821341376621411570582,265862395022569459364472591800288678809,334986226650931677965451236856615932826,329669314667782341886507307093751010205,32454242362093741088905258800255904,2911758290802637286683556647841,571203542558140747602719095085029065259612703728048819121062571318298992945582281295144815482002176644003,271179956122054270383555546618413192100,271179956122054274810828167504234025893,4912455596463784758257670165415,233962301564954213651421275946368668585,148459852714,334986145461866096401557601740264313772,37321971159045143031472553543996334,69726994941178792123449683334643311232520735016390599374453142887874826122047043998194681023401726896,40891863459700451058728490971698098,289791500822561956476607493682885170099,149533594548,36348603640774365979220955191317430,41657524977320113908159717963498964063937754141626,3961659608259324773984574608317,42594189297145527381072347183256511,34401314102605517420796239815283650,35374632025900666463176820036080580,24015016763624158979734246875468743,69727061698925788175250788898537284585771954180958971733841431900017159728262834892220022291581801418,4912455596463820795857493038027,329669314529129430118844100839923422157,334986145461851585601670849906387719118,277024525183295483382077378141285332978001462891979983830384452909006636806887616831460303,329669314529127012267078770800868201424,44542568424457712653901311507502034,40242836263157024156124961383420884,41945152189828673927506035142104021,27099339509208760423651869536490455,334986226591504507170974256626002564056,24016036850396227171037260188619738,2733473160643470340087429075931,180789044280418483373714350468254405599,3268289863133308068728265839584,40242687689799242288995239051301859,4912454387537965143628763894758,291121134486348403863161126539186869223,273045939292017190244834320156110766257197813685601202090860741093861360830787349827195884,305741993383089884747231710163694392302,11280364530980378038400388012060403033425221266563219854321,3941850149484205748954369037298,291121621541477460303176515840265360372,4476666848432088471460024292341,1383005856507937219655295756560047774142849795557299192,904031575804392245143645056591249485087655456158094331,24502874109260193320881697697502205,24502874146735860711267074377716734,146310009855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 36892589344282646010292283081009717908930508928283479867430972531692471003427252707895617057267871708994121382205173808475834043616504202943281876219339022182251945976665181839952104267656456604235114384004046269382947050017269003813379128793046516612936763794181886378556152704061094891894994795124233896139909164215783329987294964794377890809088901421510962857254130279752704675708728635683537091439393653248379160523152226461311632909444224011980741621026778095650678919316861232229101826457712353411445411118970939085811447460058147866426431493242240863445929502005364664438525310360851886266234806711296407066315724522949423099212210691664450413129478302641740081670159694883439121852837006410858326549362859862637191083168068679198347645904166704855008820602429378562952052472772047728144956946546590900018399258685134162235862056428091323671193737118880970747578258178431361431828296740470841200077190471616432418232422619389000904330257176797047332034984639663346346056417478639386413282851523037550690275359672143353605424358962418437077081100328930667341514997643382594670205169407757044514978009321518952748646451215423795662752425269202627430200881042157910546464435408057929003539178673427169051891197478093348478868886713970109551031864510096722120224110829141180539271847949852750642547135761949601108265665792056357967691311983941120916159300967154831244543728823208411387673152524896449476019538816522483999697351583482310642813833034962766128282787477935402902647618415038626651599436421130987350510434712910465528602612744118867679484732086244689468728274385756470435690884807821359467489271917014200035650124764875234144927125035531396590390391762875356485766840194640932709696818345927071403783335183876326975571928086931193195880305280199086062656855818841953147735935545751714519717188054397158977988286799088699148967630519225739060494672339980379896292878990870644457798772432897419452923974659006268147290948936142596602495649828687289670831317914190203895559908329700539608375612450917843945465155475524952461636478761630191546107915391250523277730617628434875104381688401472399532126238712445829112383710008870415598255148609515839565113499291989833970358747332982465385754520008831191559126007929533239396408752694111614814336542057163903310998110418218041326187266559542317679987950254334798917266088935402803132310610952410174793984621505096090616711349951991916532987785707806729297371922746743293797546990310264915530745042130057100184761626045920197848754493163750528663984485807455679375866020693614613350107596662606987716780021213760886602019392822388143853156750283980718970690428917804500427856874354111159145493787608196731343232393152261814531053670394794747763726770818003561759616184952360650932676896092756751902430846582374438867423159838979385421131465269282890316073084486005408083498655346293590312684011224707382226557144352285553716801600058068716743395046709327801148489454138347734348018144130713825889464135996144312134623617466102609376240885747146545405864669010380789474740257865210509347887159087587820392865695283117947773492843570628326118165847440)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [210383211504384073333256156889611340404540338685135389693362280005323264207208144510030849,40242836263157024156072184019194886,180786690877146625427060612515202601997,289791419692923541869961864077247124499,22068856212264766416218882123764756,271056646346378043676212830656235705604550465843133385459283521370886444454109040342373398,4199373112531194322840518399003,42837340469862738669863241236419616,43486615319706200879726026239841314,272548616055607403602678977400676168124851834295525428611604913301565922945146640468972583,274537909001246550171300506393263451485253658898714819481366769209138560933196773971104808,45110475893359959425771834543510571,45434994447018386152554990564086828,138791064621,138792375342,138790016047,138790278192,138790802481,138791588914,138791982131,138792113204,138792244277,41944676733798531495709248820712502,139867362359,139863954489,139865527354,139866051643,42269195287456958222492404841288764,145238496317,145237447742,145239020607,145240331328,145236661314,145237840963,145237972036,145238627397,145238758470,145238889543,269067353400738897107591262170936199536394164479222420351337029278716084854687082822931528,269067353400738897107591301663648422244148641239943994589521665463313806466058906840241225,146312369227,146312434764,146312959053,271056646346378043676212791163523482896795989082411811221098885186288722842737216325063758,44218049870799285927118155486925903,140938351696,140939400273,140940448850,42593713841115384949275560861865043,142011307092,142012093525,142012290134,142013142103,42918232394773811676058716882441304,143087670361,143086883930,143085048923,143084983390,143085179999,143086752864,143087277153,43242988661935772078342186262140002,144159773795,144158790756,144160101477,147385980006,147384931431,147384472680,147385390185,147386504298,147386438763,147384996972,147385914477,147387487342,147384341616,147385324657,147385455730,148457952371,148461098100,148458738805,148457690230,148457886839,275035232237656336813455849148698049617599638288790592960622597001433998818837483329328248,149531956345,149531694202,277024525183295483382077417633997555685755939652701558068569089093604358418259440848770172,150607008893,150605698174,150606615679,150605436032,150606222465,150606419074,150605370500,279013818128934629950698907133872616338403287495169374700146308816579274794937750333592709,279013818128934629950698946626584839046157764255890948938330945001176996406309574350902406,42269848960903835281478738002482311,43243404621879115461828206064211080,127616597381139409817474135336864093321,43243424431337890851080237217977482,41865151564820039224544776565167243,43811946032154885476094455557788812,44217594224227918884573400583509133,44542112777886345611356556604085390,45191149885203199064922868645237903,43893095480028267547037878207059088,45515688248320401180953658309940369,34401264526974030852492955592594579,40242836246231619887554211526120596,200934070012598127132303923793903947896766081939467777427585243985111113179683020021863573,1768274060123273023550443659464150536858998653853585576707329805757419274352582531735356871830,37159692081219635016118158491751575,1898644362608680133071624183522357167629640387248532596570059013510597551641249193291148596376,30830976061325863755319075576124569,2931508511770125558515583161498,2931520601028285667213412930715,37322020676646271670718814619047068,32291636424574613711617968346076317,3169281252668908119266956416158,3169281252668872081673844429983,2733434475017242671953838478496,4437086614293784211702045217953,4437086614293820249297304687778,3763492480381300689683561190563,3624840776211147409582806471844,2674044787859293618926168249510,216680227991626147812073671582868935847,4912455596463784758257938601128,3941850147122770305940413682858,3307908780684068547398021354667,3307889435804919377075756274860,3307908778618033211142551573677,3307908780684086572792720856238,4952064842608042356492755145903,2931567749578026538715247285424,2931509719957967308410813945009,3248480404358026903089242707122,3248480404358026903088705836211,2753243933792595895187973280948,3347527697054273456135469601973,4714380351965818014969986159798,3882421773157893877671758271671,5051104882929962842485103203512,3565412400770423373424913290425,4575714142308998702820923479226,3704068939906147500674023888059,215350837716757361802056450171237143740,4575714142308998702820921644221,4199315081582879438439014732992,4199373111202938668743985861825,4912455596463820795851050587330,4912437462133768681051288769731,280485769175762097949789580204547708100,3090043418600422826864724939973,3090043417567351111140193866950,3090043418600422826861503714503,2753282622960706514065220506824,2733473164185317266431576446153,4437086614293820240499064181962,4437086614293820249297305212107,3169281252668908119269104424141,3307908780684086572791647114446,3307908780684086572792722691279,3149471793893482829642153792720,2931567749577900431328611144913,2931567749578026538715785073874,2931567749578026538715784156371,2931567748397308810611199841492,3248480404358026903089244673237,3248461060364195340917863093462,3248480403177309174984658392279,3248480404357900795702069695704,34400878289681773813847194585011417,24014927634359034497631122274653402,36348613611995264012428742509991131,40242687689799242252902669551703260,34401432955729768767786889899152605,36348613544294680262278551577203934,34400789156790314666822143133881567,40242836263157023597555461481075936,4437085405367964597072870511841,40242836246231324739633639013782754,4199373111055364716153771660515,3307929330356966659838521578724,2931530272877618485211369182437,40242836263157024156124960578114791,69726994941178792366350018247902409901308625928048205060366772818723699567783895245938743923864671464,36348613619248818930118715507741929,40891863459698679883016460899718378,69726994941178792123360755009777647250029483260224988891714533691596584734927964870297981843589764331,181245115454917082018488752111769658049384592708844,168823957093254055133703095283208956804547094123757,4549711394572603867728902718383357571207632113,26611551472501989533895802172478706,26611551472501989515868194491077875,35374939035030261663501614721930485,354244615838900883189965544579389297911,5620457541502900817219817707998975871757128953,281815565128545608079776399151200638202,372202987712335879953086845153663128828,285803330275256584802972368094839117053,281815159054502161532197105648929248510,30830976061325863755319075576911107,9927211731502707832415701799555763853263309354081838448378214467108491547677937771656797638736765569499305223,265862395022569459069324686621476656393,37484418632984506334753979539854602,33270094733350513135092641577808200013625294928328521798163439132643136878666505950476,372203474579307724337596985681841820942,3479275619725248328983523385117586881175983376,3114405128403832712753000328021233302698056496500839650578,351586728002396426389944414199244494101,5051104882929962842451007739159,157122042436485520159703673733862617460938336802072,3746884554131760994724474461358798584930211098,40242836246231324721562065900442909,25962752094399687247816819930993950,3961659608259324773984574412063,36348613619248818930129712503493922,285799435537612702230394078295844394275,2880193821469335973430541766318724724397348,25962752094399687139712835882325286,233962301564917945138872997732151694634,2285681198112232488556125447240684473215860184556299746419060923597884330947227629322346337581,2945653665003042088581688901435088437089582,28559851265248772599960081387230513,228286848015136392450849957315609113355911236874561481759403619358074727711031170046530866,22068687921332918247471179847046452,24015403003335005581424214561461559,116933333969600480352114218839570596634801348810042,334986226650931677965469251263178478907,24989711445502495691966087917868349,233962301564917944991317059540984763711,37159860451945310204367207345001794,11280538137644487117459915507465246349910508161107757503811,285803329859305104825625751834766808388,233962301564951795799655930503409702214,34401264526974473646414915732411719,334985658634516796935778865867843704136,372204042546194121397460360335843202378,4728248039213607473803321072649480717419746639,265862476172013705378482625205320029520,751327671079381300143742187551609514912241527158019409,227315350190570389639691804869464364370,2373971972710146969380657909356829996651859,36348613619248819002193903611188565,180786690887019922300633359198328100183,36348613619248819020208301852235096,36348613619248819020188510105638233,7405832655303098032860191661279645585153106096633852204380,3666789717468756055520180534594975302442822852179804280407148453795169,5268825141150053860269454464354,11240909647793338245559957897831933917141210467,27098388731364037204309181976843620,221990000517053216349023387114980021606,4575714142308980684023291909480,41378651200962255605622576806565225,41378651200962255191273814338540906,40891873363221060201375107441661291,2931567749430452586125570872685,2373973971095984761285114265297955621311854,168821191800840131848027118312841203506587338118513,24015403004543931401038843735184754,285803329839493228493781202322612229491,36348603708474949747400941826479477,41378651200962255605637966211028342,233962301564917944548577176378059789687,2901980534962489597410538748409165874566520,25962752021863252519134941309998458,36348613544294532688325962169226620,2439425823195878592472441344927449115694464,40242836246231619437187652528805250,4199393671353677495840956224900,36348613611995264138558121526695301,1742442458414731581779862038066639269795211,36348613619257083251618719209002381,233962301257902770029004739477326796174,108163253709872121097190618865302575331717933471119,2931530272730134617810258924946,36348613619248819020208303999817107,334986226591506925170187438473491518868,36348613619257083251634114519373206,180786690877146625427060645501893612951,180786690877146625427060665297129739672,27098388734991847698855393933858202,329669314529129430118501833881687594395,181246185890695916976885259771560672695349658686877,334986226591506925170187436274468263326,4912455596463820727671933408673,2931567750906282192812317611426,36348613611995263976402144514282916,36348613619257083251623117523522982,200727545010072261828227523482348885416,3248480403915305045320213468586,2931607651213929816947837670827,1742442458415276322546730454003616658527664,334986226591469448026535107444248155569,1742442458415276285070030045950112242636214,233962301564917945138872986736766784951,348928272010818129802198241841128773049,40242836263157024156074383580239290,25962128096456822748526503732975035,334986226591504507318584238012697941436,341258444614200919313745958197302217302307576102360510,334986226591506929154738201590283113919,334986226591503298392206174830169167296,2858420404312691463324768666244577954469313,334985658654310537019091836544430642626,3248480404358008888690196354500,88431287059663199562113333663126607758584455468485,36348613544294680208219958858782151,4437086614293658086717048526282,265862476172014912385984982352971142604,397739251164516792961963471,273045939292017190244834320156110766278152458875527006627380780863418109908329332626331089,2814859607507293618933214021940750292456918,271182714529760371142857923549102609880,2991152096374000095274051376601,271182714529760371142984030935738750427,311059148814575586827084950650304992733,26611551472501694385977413647635935,1030085803425866628615685379554,11683460271360928952060639893886437,24015403025094932410672598896252391,26530045435023261973509337843340776,8511600137222699207884067502524670758662865537244657782739217776211227445429723205697216915609065,7405832655303098032851550218666524904986008249998262932970,2177945404801433382491942101056731835012588,2236792334680204822485682750718861004386757898737786578234366498993436378168863942779296191981,233962301535207383458027994200604153326,52093929536524157818354,269076216857204261976277352610873412166355270268197320650800139348226819570552598208878067,138253991962742876746046859520825103861,273045939292017190244834320156110766257197813685639316374817525963674038002912773453288951,69726994941178792730600435540889259237712656376898356872571725738671290205156761996797822216248399352,269067353400738897107591262170936199536394164479260534635293814148528762026812506449024506,19148843016445345784024781799429629,86177519102,1916619171904739492077606825798269928510975]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 289206857011695078076371139617280900540707162758784559414951388563338562060813597081555036798670579631234518916961850159213126682396955316721614783761171632149076655985187882071122239277176567423304318194873281783030322684149984307494910241441501512034510552471677930315068576451171327866499093599738626972322777161223119385664510025173478304338754659002524084081078429648565761733536019124289785527342996952767062792100223351380532638228301099467845233991158177862390956270362519602933726339340309382222650802843632295157484778565140375858376685925917539456080625163872822880863361111798529701287255269816003723919350569447451977424724354592031392284754186519132991526711354502768022144585706986291033263162288070221108559471989390978988174884400943357313888760115632813848594152621539247237026254016973174043731308374559789185599773468575702249738400987420775810358086243093600374926815042288863283254507188904145897448538024219332238389096277594509586608694705428609949306277211041254790844561296902012071960936439043483943056551054959603601986287538252391253325296664737173046068097537998942445543815715495321645923715818066696195724539267670441837258535535721931753726467422496465316568938315062970696189992652509576705836591358786001762581784578989718113473448242011438118598339044866489165200785326800856593761696813360262081937297152724865055592208166334717036807958516497175435013277274291811944539859782393888721757924776170608980992154058859619177058307390051363501141225887980776134367514053026140252336212136971685670067709262984129871664227922343773289754017500218399671059562433357064570924552805549259820696973150221433285590646648699241674002969487124415617091291531284297853343715672363223373399708932123064682365939055803693372922524717981741698599041106887174989613389636868305475647157604416029372325104708117191379808657513266419206269229495090781616838570383442325968148162249529125601500759006460335477350486399155296285648126763858395755697128711249435387756567931741072588003211175723576814647459249383221576747019838164926801984991813628730338987966624514077128992209144749581449710870299278822465639677339399064747141103354972907369588007628777972236899531368546019553995959695681261242738892687887654480467641106729062489914736076559710719656240778415536875404625252369613033659992137786550076956739723394452629309433747333391913421860724308708454637480683451901833654248975932287218778342529782258524620008952043659361297918854159007763887353833252977711384180239110720010232917788509491430741244094617497605876159446049169672512008344700652225010108145271636304355863072748143143329695003673988399416587622017249670930658916043138957117671913408167648725936347510235397693938311590151769792066408091475860644666513377219852082633230028745505034334642696625663224647187470121898147919074569528537689538283602524660396187528665061504231659953926221491041024624037564864262600346615892233347255436926412108601155505770870843543245950547371477814633533036394962305571380499231889940355376372551618566356582752403568541062579136170557083439410956164245278212754803115936955245851684823069896664849636076970084817882292744561746949163076345537913403666139995601157257940040096618109805800070216331742126577738470525075887126731955226949997593187219754035963548869544257513773577253160663059775761179536496478623335169495000114154226036159075463523352997974326310808769338675543534742365187365059966230072794156458711654105795771940758675772188071866189160822467661514548473834012982514259141018408268395187574326568435660587653236436544232284883897999863736398436547793844451507245360836418834730914711400948543867463853046106787955191542325045094315682009641816735606374135236239204516424121764205369299439894181499301711209723958292299043972197090591038062582449981297202747806454403466222486695264971607179414305342354330717495645450575884271840702010009993270209698872950795977216180475263794241410026813840454872941680957145573151861083200116868970323282568576243068508716915602840375534508092403213307662805818197415789933873667361325553470126827148708636378486592605920355110468442726041167244435480148405577230071753514801414242180957870522737757553698996090156848100014295118384854817275002991724387155337214770844206970897135765191195887993472710272344899180489048061934127595153837225490492366652729)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233962301257902770029004739477327877632,196734181561770645089277897438253913601,234617179610039283159018800368784086535,265862476172049973448723401007897777672,41378651200962698327495732555650570,334986226591506924726925142144591861260,271182714559505990934475874395163989518,7131445678415403554862624919156131485453484871274688430202735602800147,279013818128934629950698946626584839046158860337506562365804898311235777470611535584204310,354245183993966258135752028319805183512,2814898825899734948486219871193763530479129,218001829662727834747198721987784578586,334986226591504507170451836862151267867,7405832655303098032851550218666524904986062293192180733470,275035232237656336813455849148698049617599638288828707244579381871246675990962906955421216,289791500574969112473386972039515608609,289791500574969112473386983034631886370,12359444931795062369231551683891425975735448172709901112868,289791500535351403996074101564446774822,273045939292017190244834320156110766257197813685601202090779552028276844773546683946669607,66088858179353675268031404005543874539000007140844163016267309,128983942544662694295178733459481759675131256477234,180791640716103037802978328794078910004,26611551483382321910427464744834613,3683345481734101248573578048534334936008174348827112636094671060030717242392352312,233962301564917944400877120798183134777,3971604240612295381216374363707,34238985495088146722386423364818492,1742442458415038590909604812374814252602950,101247788698510399139044794251192142740578668020474750356428359,36348603640774365979214356245157449,40242836255903469112283620210808395,362234832558000212017263669949102102093,281815158995070158871328370235706611279,3307889435804919377075757356625,312389269503781738784198393634795230803,285803329829580036330057194135986017877,4437085413632196007489959269974,334986226591504509679803576414528869975,10073995642926072409158794336906999413327815071900227190844356687117017280400974215894092025564136870314939995,35537218114064400044272287634527837,37484418636611283793597867063973470,200727545634048443732645679314963469920,41378651200962255659665772335011426,36348613544293647100473241506715235,334986226591506925170187458264700819044,24015403000916416018380011912566383,26611551471292030570492455897831025,3169205089899388377286107469427,34400789156790462168706140703266421,19914371984280752450276400072592597764486571597561891083544396689228626163215282312827,904032306555553959089378854991524403604803207920096896,329669314667782341296247521126498342530,34401432955731096933360196986869379,329668746621658110463587248389175547526,122151212679,24016086405474498940258565040117385,372203474579310141894088338353777874571,24015403015424706445376282910922381,289786957275600183955413390601866614414,4437078158896686718790319642259,271180037271499730046202059479529035415,291120891097433160043116065561255810712,291121621264178891503251327662302107289,25962752021862366931282223063635611,1377018814961397298710094143134070100016189727008233116,274537909001246550171300506394669595863703271339163572148883550308695647282595405801887390,27098388727737259745465289083917984,353584951580955029456525739244800513701,4437085412451604391172205090471,40242836263157024156127160406873768,40242836263157024156127160138372777,24015095995414188626730668753360554,4152127990820226573958276153550868164364326363594021326639509989856940,252563705030939839788697532302248220333,2700778631159290431109806842722149849274035,334986226650931677965451300636611843765,40242836246231619959664587495085750,40242836263157024156133766066607799,231768110670004899056594748965131490189165086334049389229743531922680365190568981969671864,24989711416483701102559725712348858,291120891117240200523801915211908847295,329669314667782341296247591502758713024,36348613611995264102518327780742849,40242836263157023633650230003930820,354245183993957794326849152608494524102,180789044280397931634582743388680099528,372202663164052316589805480618274985674,289791906767859638938543304787067803340,4437085413632196022885269640909,41378651200962255605622568215615182,40242836246230733993472114470328015,35537247862103076625400500556863185,180786690887050145888953636101090940627,37321971167507476194809173950994133,271182714549567412066571908728794912471,3049095516376232303599166139747339716335321,279013818128934629950698907133872616359357932685095179236666348586136023872479733132728027,2285765245982034182653171473934460054861013133864269371752932827353247622402651820445197047517,163707095806951563424863613256766459896982276576992,348267877318712142683245419468543039202,272548616055607403602678977402082435102944715784075397961577635010500516067191431928125156,11280538133259982205459231384879482356524236259778277807845,3307908780684068547398826661607,351586159847331051444157930458828609257,1256612733161757723910331194189953340306489227380719853301182694223600072506311244227686023913105759049452,281815159004973679185611412434631169774,69726994941178792487774237420923810965585147937988347240895821825247831237905839095505769095885133551,212686865157322237048653658938628544240,354245183993957793293813470082250151666,3416560508131324734317670229325169789195848337552265668928819103006850242737247993,359053624936848659371366140,233962301564917944991317048532981880575,233962301257901561250849151631009781505,2703702151933648721566110947074,4912455596463262281318677255939,3238703859062807058147065196351822604793138977582979941212307840141969991398758150,389921837987753618054738029554258287409705999319859798030171233698162417243914,25802961178857867018745962083240354258391265989588416226495493536004338167152081540876,312388539099347892855931011531362998030,334986226591504511303098972332470572815,2931567749135250637747737106192,36348613619248819020206098801792786,204715715834672573900997489475398571795,26367786158194048610117759833052948,22068687851210498055109441380161302,334985658654325046490164494525854914328,4437085413632196011888273790745,1484762178059136732249837222251615662432699516343195418,41378651200962697913131583367780123,233962301564951795799818077685402310428,22124778662765006216658684368959953019809994528,334986226591490000208748862462601467681,334986226591490000208748882253810767650,195463514412090474068594689445206715201526654161214958170148360698528479296832143244039971,311059554472671179879322269063951554340,36348603698803543262561294213355301,233962301564951795799655915099240568614,24015403025095965428340726094665518,19983809010063978008470333803460376989959362358,334986226591506927531406708697816897335,2700778631646068291820592621434194481289046,271179956122054274515806374113321949016,2700778631646068291820592459300206359779163,36348613544294975410161736666748820,2901971893276794588750624522022908462208917,36348613619248819020206103096760214,28559851261621995177147189905332120,233962301535207384491171765316928673689,26286993318060046896767398479763376,981873342138933371907235151074264588857644951395211185,1889953984902795601801173445101741398488512240691514041185814560880127238829676482,8511596062155614272871185914279497955325864655789183214320621788524973722525386336706296611772355,180786690877146625427060645504041392068,41378651200961074599653096927500229,2901971892952276043554826052449351789287366,329669314529127012267132820575480059847,13732644744760477662857886165045544297675492750495447062473,40242836246230734389795478748698570,40891873363221060489669272447752140,24015403025095670316473141196265422,571203542558136668059785822290104686088225000159403497270122646473906900779982661388881792647350009108431,1311110206953220152616655447620439061811346250934786001,291121621264178891503251301274023040983,126832664939099763261073103765735336439655943332257786056133110000126207591777687801698287,16949922198680068328986296004262221413019949042,126832664939099763261073103765735311883807232897213021675304672343866674941787832778528759,6875207700517270110132387209035314479580146807475481487319975561533439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1303316257673129562543407748335960828472919013558992879643085599111673349992930886133013034427297799214840208266667876837451156145949034821350133984296573596628269928402226150703575127403055423022887604369434872947881365455244588494208811549566812925268004293253839143823794640927248576996044873476614748758701188271138001078129951063045083192714989190241981424253936515297705018077033904439172793269256736267445918661785690643284617224790397363634689006037193270760119215146423594797044717484851460517636364642299882408779865474076195610332706976931364969330462024257964618839202570172048069130957653907559749882764356011284047436041205402168597011346220378976300128030395874863461494900152884005131611757787532534374336556378884657469693286593206773947061620192144769947664373327138084058101230808000375251767183230713715425390495904126497008143816084698404673315472846569231335350227011658987410670520999191510239723588631745320210548373262141720828187522915531089118469697987410191730679742245468734679984517010739286693607792977854240920937195846681205847851114595916968367431234476260966748349748675692958559308680875844020313504678607185792560045997181302532184541189179153428262186579537368318304988364414694883573219358810973811876128096904422790243558021787074617896275548833911585036667143472120302970964626592589898257769383950883125535260507857224027052968096868232181790968225301307511563833865199807476247241893795471072162674284695792917762044465081157594623037257490818782355022370206828557379540688351968362237393975576868003858158130679869902300778775367634725489836490667932839187906992082789856414444180656151485547031413663621212723881948123836402475661223338903405580988882564748807159351680863821284621817516082763596427100218444730783283565028255452773908492419054205802043180774606297693406721535422227713418837452533690525211938785836618432761737432658281868187178612673303825754256881491761589662756893306215742866067445685768734143708803406296204498314603955725985833740001538293621090545949050468386024617268237494284649707986294572965553950039466748938037820750238004741705368942936724978966340521522084900338835589321895345574921803911130118599238212423563379390980797808257742047574682125057751632686270971213753095294292149775964283557518441034412763059165214464986911595902254963855867498765004743059540619813293737948981430451508510167100601409796449232162685364857769849767389966920564032776290417551126129313954197014611780866915969435037581263060780474035216414097119938448382478594976658759417796110019645117513230404367775780347952091258396811594538657386084109374647134125433827925351198783873984425291066937932426002842349482554307668202291436850352208384218103268702690606640626343142266353337636046890918541047068954817053599821067177725846305042445911320758342164036521571431234812715673325513873250743037479560999867047612517878843110230923443672357271358967109814451585019049539206416808432137627345049996792423795809008211703938444880128920524298735828127582263172744778562385174317047104186522417110500926634529435102365965119243407615987038521291339006510348840654284251402322322034090833163197695288032514260120186861848326107235992735040696054413008303606536147788938311030170091336159825562988539698925948240790465369510010291767548020118479543985108345429448132719693804407068845277236913776936193601653450843931002115141187373675945663697984436553104814291144113403070377515866867097514206568262825147721010515301945)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9926833213547587642999235311114083488237220676858368052969858610383133721668163965182470237350156065578588230,1889953984902795601801173445071806190666664136904672111202846055386463924374640745,334986145461862468295644954169500768363,24503517952944069847036332861757548,180786690877146625574670626888589121646,271179956122054274515680266722927712367,24015403025097441311990608369850480,2896650335486922270927977336381814061734001,119857585710319015125355296985217002404918193133682,3050580465614582504431130122356,1484762178014578799989583849769241347192864650082818166,41378651200962255659681165497800842,6794624082069071378408971651600285636096213562630155426063444928632975,7405832655303098032839588059269133716424428897701885909138,1595459957349382108992000183049648198050710214917855379,27099666285484579716752877873043607,204715715834678618530095582415434684568,30830530399281401352353118770600090,25962722349988821341376621411342491,3169277630613869768457377847453,4912447133983083493446827645087,271182714549567412066698020513477564577,1889953984902795601801173445071809114205156683475243473969368726496063912383256953,34888101777375073651259213396515194,1889953984902795601801173518694452068936968022833463956312087798446413951970744719,1889953984902795601801173445071806190399044294852739197194259624896789287477352887,55661182876506036890938361972925225726295194144375898094568521934838700534,41649098505847079357287038931477367643313932134381863072479199847428089098394895129635103860507991645082210380337910262143487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 137621201756717419632736594707526878596095342868609534829542415055744086096552660213507544868400421082450611536190575495813773316841401246928439307705154780632285859659520608741178496104373560697707028148514541552136887567997172811390567959908527911085233122876655463827917271644151014647441583891929965277629356441464097306760633921022890205875884279333605314780910429351121742654727173973046232847548691306647085589042874192120069653555718678442201125525462992724618977629819814729601501698106118214103194952477374733542181481389381974227278840834403206379871097722926549873789194889714916031424503611147697238926054091504038560952792508103502760644265813137077930329977656011801927039450896991227212843778431029446531865190159180532535942569604024238088834612043577875844079559797871457157481113273084300907633143037555681419568420982679355871449292513883801121965846803156342194040377179859876547103455852708080411550914882892351859519870843858603856563202205120653011162271408514161684044515505870490694861920256357533551975296302221049476729180060902226095111077615017899658025012631931815297916017603577610469709520865996113793970726323411446619467135412550154452962952469340383933549118947359378313197836539341435425503857994983165337069126265785446656379281415985669201104843708195087488399591970589932754280391622717479394109419282560298729449721175772218039583063967005278551520350515060141315953727970467362153241108054590013310966705964495588393885575802839080598696054268676937561152180391766486266450749552105150800569546252959428772200657827814334004646982383165016608367673390502116329013723036712091593227580941358919856715624815999914815157554344976703693417492012413480880276706056919743677677132150866567617833894020331306516145238988619359277040257254740877884597345203820293487584167921517051072087051442749413241088001853717698048985643787415538133426079585465614493264689580628539812798239449846118471933550624504426535611267639933048756864370508303310305317387528588203037927077896611247800010847473650219726526952489950848394620769693815253331011964442502411410592736051072934901779714974787152216930846024012723969831933046647077757355354235967596936904378402137686431971074043518203704270589892951799760059116146091069404970869455899933049486916471870605913586017657596023804374808318860327412219641499236712346018843678121174438049791411076863979773746745683135077307345991618184298406340756071294366735420057965787265652058773771330471859294955714619571174213636838995909569968000475137783360966015423838476949417056353254753862396818390145697785789863765286635184003848463121094208594077380665366096660950233983284047714287995430756190342605068952896126433853504653138448689172501042178231753683931708052224305246160643246760492756793834125795511211272150198422312639227431728453475928507004)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [230707273547704541235494805306616966601445836287178761254681831724981268421149,265862475835275876673440246468148992543,33103002145452433817909320525552161,271180036974392908297564157524103141922,33103021987555305858152680596970020,26611551471292030678585444024490533,28559851227771334232054041977854502,354244615838900884223001227105633671719,5620277838513471104152997434859958932336876072,35537218121317955232211248051067434,28559851265248772599962280142051884,351586728002387962581041538487933835822,334986226591506929155026502343768939055,2249014550538211739003293748385133329315457198810427983048306910080978020250332304439906835002,2204199759058853045105387902801851910756687597630286718162524689321308970110569957975270005307,218001829662727834746766376423557012028,850780496270947030184693008998123726528879874283497432058440030782,200727545010051708318298544116743772735,4098382324281662226656994988582105722876807118581633484826144511662919139143883330,2249014550538211739003293748385134333651740851374606228530426054911187466427448951133638662724,16855482831516038742733225420195815923803972000109873588327031905181996969144418496184900409268810,199140794345482287699605245233434311203093951683149,23059329904700641910780984190823566856069159503,271056646346378043676212830657641972582643347331683354809256243079821037576153831801526865,15353445833872722322482995186787668778431120654897147652464312700363273617627942147083479354350167,271182714549567408672370972777689913945,4536115777825355249546074102362,449627134000744781320016818699362989896555646322705722973350929870019192330843,27422946905149826026989546490665565,37159692092101738334143883918809694,484814970777868088527395423,1426203646406363384273394834016,21905774902143333542426947486849633,32291636405231357677767748917238370,23853123972658047252902510973786723,36835133924360283479665662222244452,36672854840491326993900825301064293,4912437462133696564074226686567,3169281252668745956693143198312,36672854840491326993900826643241577,5159836853209985630387390552682,5110356733504985671017493043819,5397655544949697129464526445164,5348137943378281918468561476205,5516497788721093635854842370670,5278660957928441062175480715887,5358043881839388128300522248816,5556114288125048972284382124657,5437269626206829298261298420338,5159816296010221388152397011571,5278658539781617894542712937076,22068687852418981315028874801879669,28559851265248772599960081120139894,28559851227771334232054041976773239,28559851261621995051026607250610808,3248480405686318590380841638521,8511596062155614346997123479112458403041095749133100204171350580965636972686108392561266950314618,28559851265248772509870494774729339,32453905642403350847580440816523900,24502874146737336648951355551455870,25962752094399687139728229582412416,13247584645229733836846057142770467518093040257,15577564092362419610404890259659394,180786690887050145741343654714395564675,35374988619123491063346348387080836,180786690877146625427060645501893745285,22124647882680307863585052748018757086106524294,19983776343622017019636671540078572498660530823,1377018814961397311337922372282001047773227418799970952,279013818128934629950698907133872616359358663748135176472586742466166919278753179873221257,1377018815095212671564847581162046185396555404418620042,1211817838318201639699182348578584454744056317436026862603182912204324235407226578978495200830829637311116,41657524977319448158416254658033963592196535982733,153389468671470866810953891695489546127776458585510485262599904547603219352243181698952850890686896784,1676260544721728074391595157167801099542558120644516499,904032306555553959086863776766251526758219632680901268,447606166683197760683615782468577704922341420401486074406953392789,48552154674371923909272,395349592170752814715217919476540533090328029851061699469520807948533345196697,384494083804754421394258139631976041729083968788657896590821659447791489292954,43829788191502278695579,330041766593454182076881564,27422946905149825990960749471701661,26773830569670458128924066040617630,5546251880586926886283386460831,15745110173908939150254142969809128699843418784,4728297049179121278206568344148675895746468513,10073995642926072409158794336907002130517744817958028048757998084415679829620848045836607390175995485383727778,984800728847886252752229897879882612347094704056277667,168090530201500326967235255770181145508164921727652,110355506171332270396523925940045996997198638979749,870531370080891587672577445133199646812255966464110723176371165862,2430953611362396539340380868236401094297677196968004233141626540062892783187368615,135576197800,137186810537,37159692092102476203906832300874410,108524213413721982187621044777635611778373124201138,13247954915654996133583310063550663203737410237,41378651200962698327409968498580158,147926982216577348596091588045153171326654662989069396396566028753993795089428002744871494450138225343,44542112798440445962242664922520256,2221506863867792269269239825649769678379713,30173966186365757428314753583133082653717559428995466332096558962372761448541644659396,135573314245,135574297286,8544987156874821434848864050511929156982385962254103766007637143739316835892414290906205802470088,12163225703032797015808861617831786164527008954315334654669,36348603708474949585266953704741582,388070205934956382462778065,33103021952493062383989320865028819,26611551472500956498200064340237012,265865153430275555696502343447651556054,2204199759058853045105387619704309346773816417144145676705514500937341944099942587989461736151,13069936163378012648173929256507739841480794166447669615320,122050105807928846778535973530233553192811432614627,11304740793658620999348023434665588310933282274720942660418,8458994099313941871487275095632207279221213628133135932774839833988308524804523646047612045025405701109947302,999834466600130817667909504981141722675341968474741672,34401264581377316174745946485431252,69296079661579811811223757583419042031380182041666649561291487920032223462422577993845050985611043420691499162618,6423393252358681446880174862007055842009291775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 67956503785031393627721135088890000257290484825484076654403300043021878295828394112771657824833963285020933656638257080827182486464078551720136439270326091969454551480781597294788152462625198866211387681850847675486038506901974814609586140940176709653105861258539976626139970914065755706532373526520414800328713892352940213797163371364645810285644016042913806996867992982067092209724792336826310155377871865429960171184814008403935950263742851387837164470535847568688143644373203983733131399502339467511354281418732878326802075334555848603257270503059996937735205704085318993711209497763178119579263216770363434003283287843138447685470020624787365039997021605603184235413606235075893070021611639778115159592913123299636991245471913112732125859754600490233314877726602183000629199566838777076288238347148690533905062692078336804723249468639342930760623064772787910249917891755715496822264155462523867736977499017385437626272532734923445640663946256867836254893582594465585103090139351554528609804838994462959049737905437614286944364617069531299031678939523429786538997223912230774123581039967718179365432992510516906914265630251631689632387058901232726244914260387705900048719427089298311670031943154895621022614834158663665723802763980995084653101834081467258017409390576816234972019759814412912893711426062846170686934051413506007776468163732424200819775242690941135324405414478695223552003267856111007088489476104161750697391515763213830134994705633147818650028451554800621282762401739026807361445736784949358354849406511320038376838009050052559501839647087876094604678378368495629646529967254959511703279006388601604697304094508484575231668952421840756963107067282510551269994104895262193200788277494065505606005767217194460236513648017768892670343620291745111843931393380106984202493805747693660266873422873197104230227500864604794323367902253158817438492514188163139305836604805474376450832133699572178615045248456902192534814786775599917004997624528053190454700076089641762968877792424766667547647872337578402494375590883104054091293454072355967299175450435857706204404564066961658944119419426404248294593004279342033489462981422051303569345541063426305421480309385657163544480184002451533422968813689164748250729019434075602995098180907645085048514476033290365687742491452445265897233827962232205868235151907465448934921959574647243489139455802732874388388459997967527676700259346500047646133558851894961216216329652520397219855095986822945773660238174030649701593897649401189901719361168047658522509475857541023110283374311635797466459983736116537053058890795715630887861074592771613936873250822596827624409925386448894987026851555657891548177402467211533158478387388461739116879758536878045464928999487622597956776471171478359867958898464709930457236987656686585689936772729814323523647147203735953526838700004336220327345135361556554422509467479782348779977715241262215453935296530166884687778340592576580833213031258764347888042938207350925663327453536318527092947694311325244117502127262625810282520087888925213785753762774082472258650276808574211166675575902641686695721437717882450329411214501365032002724073627213634188147903118995242027864980702291554059359145095203272896794409487147448021209128764824189941524528294181098072798461113321785496648185473979257945469032830224309372)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2901971893439123215611988925883110001843283,25962128096456822658439113727319125,25962752021863399894898354881600598,271180036964461581656322210144965106777,3416560508131324734319278172716436602840866038167820742793770951020171223532739740,2703749302401941072917420940456,23059569502703561583224357057891538744301952178,15482503044323701569955213866953022199440773593752765555470624285788491989085056310458,81323424936647335833995938977814815968258333743538042027030618797599896860274749081493176498289118664921493281982,289786876145961771415217476801295686849,417060608902749601357137479165669515812823463135494314337253484367793624620233,36835133924360283479665671080615166,5318747734346473173986278743329,1889953984902795601801172930123366329081236471341562311614962790251571691816131874,20561984040458467506681897055743414843471928619,15482503044323701569955214670176845042397369147388500833733166582273567778570415545728,218001829662727834747757170540064906625,194749732257520169509332054056499884768281898360203,1889953984902795601801173567743288842705172557830012264734190517118831911390059943,15482503044323701569955216277507208159849401450973452157766694387913074878507663138216,15482503044323701569955216277507250067678814719795533169267959253955246750113558076841,230707273547704543244240980279423438767883181993865977307201758538334085750186,1889953984902795601801173567671449459670152968837413352358657806011147303286906283,15353445833872722322482995186787688525691012042563896218750974957825205362349981995378934164135340,15482503044323701569955215875625637389940240026037667656250103359462844880784811531693,15482503044323701677799940062236437848603687495390170115540255833598906659034820418990,1889953984902795601801172930123366329081214687953167388413637642661467817529220527,15353445833872722322482995186787688524485808509369653512094503388569333410458329750041839537659312,15353445833872722322482995186787688525691159162135819344081377359139811792031609394334663789944241,1889953984902795618258429122175804786265038504484609723564912194380290021318368690,15482503044323701596920100060931620077593648042598620522356027829918842639354527391155,246687807762298498210787843169011904238914541033549177221693648059276698260543133785169332,246687868500345965244432552577250654970438606684555263319841032569098861374127872056663477,1629755613732527968778017623796710659457980839379215425208622059450809608062467349363825319350,228784171251546179093045789362207885890895496007036015166577309271665569115516059530993080,15353445833872722322482995186787677007159257913693524259297099457686276912880549959275620349681081,1030391952449625149608256458223432283990467300602384771460830068960974040792498530240176097158784740761018,8477801237007701038029243425986320844597961784879971277991788251685576307089551461936130526976634655214050747,246687868500345965244432570678404392611322242591665103722823506257187244353081867431747004,2020867018754834147282391618997488784860460038230730068453722480746406849400250210373460204989,1629755613732527968778017623836204777874097915464058685043082630864641605293596833983249259966,246687868500345965244432552577251243472672638940972106013893169616453666594265403212864959,126832664939099764254965050538690590550820644709337562200859468102588069170482173040827840,1048270266334153550826008255791107226683339216160497596336659642707294463029860807541241792841940655840705,74375036238684561042960195271094677439037314154816066415188974032909767566027109466989291814372253122,1030407810017379826444708136638830464492928321933814705223356255908171331630168690516042341144556532571587,2281607126159563516384472451267734030025850246642585390731041305350475193782478409050812227012,246687868500345965244432560805377048755925372696869597371319388736304761659287295443246533,15353445833872722322482995186787688525490144787031522434308229696282560037034706621156085059722694,2020867018754834147282391538117648783408540654229684807394830459834973581778532767062629457351,15420195428745250762559648866499823385634136282265320600311116001071279597559948133713123120422344,246687868500345965244432552577251243472672273565562773288163618695245487523510489229729225,1030407810017379826444708158872720849451970908812937123532195312296215730943557619905014995414001066089930,18190303615955181025663883390294124925487272880073032557080478987597478221975214935552081557626315,109371047835212751832920230907627024716148550811487849728335439737844881895046583132820208684681829836,9913353851761654456375032316126526552170857296833630908863668999715771393017028919034994904636877,247185130998708284852794932537613528161861048309375858228205091146742255490564439799242190,70000534789118537194281894302125223163155503741664461795109464407947577392136793683039399743215640015,13350957987696869120229520374142658661404847927366021808336287391220174146366700279907563022491088,15387215818775375939406077806365006011952765542697502424747223506149686277508318949600170735574481,40242836263158204837828681222594007,15386820631308986542512275437835508080506096400689814944360520277336655544752837171647848965578207,102285483488,150108592584296348924358084888355290290204903985598627021941416638903882788696466780739076000706895329,2020866521188749297342111376186447029109696015210178145580270059347053919749147205949942308322,36348603640773775629360802011061731,24015403004543193477223899436588517,877108569188086326858592598543887985618277684290802119848149229032,99752125782009489842670684273282452564096319593965,126322240952281094246888643514366553194862908373235528424333209292314698136125489630521818146900712942,271179956122054274811332581657615801839,2020968970079036201011067117075995247688626562313368662404132148931325921040848021511550180848,343610791872621556206735088097146543602,5120677323338031513768032312821,188919649393116098157382657616725556586112186686971,246687807762298498210706955100884058608876312364247062447274439371738834989880357519007229,10544760683956446676583566995622087387226361285840190512639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18004718610199797723719897657414183514939929705394299151085048674546447800608250654184325392229000742444120612981952621773664883332560448369451304100212355203049682169689274016896792324149941942161801548785582707900833246815239449578936807067552041990647434261569328344531386806629475978737616174804905745121177027647439847748238603452582783537340214518535505295726258729244160074890336511635973544447660044200872714859396105828417533891119182647355789581734076569025486522862865442951116021091807100071835933830916570404664039599378566375482197853468184940923367547012808015865454393777777283773082767924408488471839519459990837726277821520106584337796841336831451147817456102033356516881424486783601950284870031157385820796076295062878619243003847064668487967051374271927722857779082978928152701133061431429094077694348036120568364186158812026935887291826945464910698236717531767900951236580376177707868127336848952440955683566937428003045777833781047188002758702212549515065263884832446920808730162555443628845549145880247889944249980902872759527488760044186971586968402765499859572913074002385069733668425906190687922866445542252529970370319946239059743973387021244672521940901437399530743006445235570545289615440065747507960880068099850744032857527332774119818006459147632031316918499862479024450093298062931691951615422398429901142753246361028731147673386806124195183394073689157309577630833753746714373325033253639969203587105468216124500058409813903604778453115806891795305088590525717299224100316905410844852974904340354755839548213381565342445333764995451862447869429805461062615194508232481680932050756298631848189162793286499802978486377436819410787360221543005202101157153933668588710998174791411964037491071806582420778183729874825288013789559407219908768630690883797065660677306036728194659085030586036609152645591013195404453845740232385711007967300286564042031208330645055566543446261746577185248026008072609530193439345177923278782295166798751890094076445700029828632236751111116916810903435219980649845665184622513984832824189628017333296465006475997841433507605932002116772016407946334085822080333027505838040028634047579395469011560134078156222551277541780477008446203795480323777423932995743420274773509045183737021034543445289257457547733720673001848431650566215004113198336288007032670645375912445804260735729730376585309410198156898959089236937190436436478398811320970525448672819777299576868253535648108668328870847947793349444263206626266429712107061429574671668881098435409057652501874774456015735265450995002006104608621243557919130941239038718047378469684273117015998504341306062493982430755706612813724711002889595667619343126800713015047374772985203058883461650178883957022226867273646313980418689467956097689295242844948911352096826616026350981736122019717486112326855890641875720596476378037497894779050197805963992516525797476403431746299889198970735156855134219109764199935222570838231519906501137573771899752137632683634781530511346347816659830253309685806324449332433428801687747489681787003643194561840630129163840571058194299261256589324883166275755191198471347117342363157725467203186269375396137556939258334621)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1287202231928277182200142455520274339261030427176410624,850780496270947030184113091622970377538553910440664842034571484675,2020867018754834147282391538117648782820041413352781644241312888844463629920936884881321270789,354247699230681711719838945666519899659,348930787247542048228223717425398521356,2836646320513669412425570823782266377969165,42594090240179210680047847661018638,40242836263157024156133772509060625,334986226650931673685770582966497189406,334986145461866095072833575474259828300,40242836263157024138059985339194991,23853123972660556154227125569822324,334986145461851585602031137876040490631,7486884409194428187977576732352571552036235153010119106645172758023247391176410852897599510765862417760788104,41378651200962255605631372899589769,334986226650931676194527776991533080208,279013818128934629950698907135078065103813893287070405711939299223180636373145793183784707,1644360053834124854685791491456983064059684,334986226591504511303081021705903939366,24015403003334267657609265698479911,960866084763298995719095220484887620528316991672524587,33103358707245695955364507380621100,40891873363220765341770689896259374,40242766921588977184368063338159919,301058098604288299313405745,4922357907851473458932661788467,73348740552325189607224,32845135913176134900829009285690555252797268432285866277889605168012751566277866594106,1211771632513133256704064048024949278598313261716763884042885334460815593546476813265673768266466449596220,4679299420636255609190197172318137525930518459469375536331722906586127707859887515374686085142807380416896829,4679299420636255609190197172407071278218960296751338532708317502063119678113630670458428859235135034908319550,4679299420636255609190197172407065850464777297554678052818395219817439056083099468556989509660884663980367679,4679299420636255609190197172407071278881527946043232656302054064841714121548937131786785968530737360393051968,69726994941178792305619373332727634279162676361818914391741934348664932889071822798205230142577549121,4679299420636255609190197172355196422903210290493472855018161882123449168418730159097108970895192278314360642,492563410275784842359538611739339898985277547918105447864660686202469088032681806349764611171373421041375241404784451,4660468099328402602666360125882958627831346625125401405646780394277687897607484211468738930005942175112751719595406106436,563979546506749835931694276048537712538770081624797076621767538613358959163340638633872548269897222452244861138607941,4679299420636255609190197172407070373593263130218561786059997121688839574441875470141522300972759973086994246,563979546506749835931794408588990410536826693341056528014652184593718001925676908753801012237068389031374012220022599,1486422505706690099261426303436771876249416,30173966186365757428314756194480994296841866528913659060250644968742997125255375789898,5659327426698670825696499918899361172663227475532356156755774250891475091448068153198477112819778802986585877154125750093,13732668690003615919140289511138450768788008045973467832142,153389502062565586018056556683618935075803712017296570449085148467989747403314530519377671738032037713,2373971310124390039708249346681830655827795,334986226591503298392728594586504273748,37352234708710463372348446339457152884494583750351977475120036436013359967812512602076648008173702791779435325677823840067413,2373971310124390039708249346692825772105558,2967431736485982150243344876365705775226712,10000865737349224923879883410413557831747193875001103162765478270376356379175411731086501088072082526467170139,19960139378827648578792758921863006,2357306247030429951114795392865,40288013329350044786530,107069505615490646057029528997785546517995098511407721356566374,2941563158437869562961677033321,281815159004983350592168292084633476970,34401264525765547826800286557708141,138078746989084502547449041093795585518331526001044083394104754223120076408918899056813079498870660976,211377918715251113651400412958826988345467809783948192043739023766075996812749854490402675,4679299420636255609190197172407070372157565060733304679995807970275611339839601845631518305119444820146888564,12359385130071333699518889848344281346536563035950099636089,246687807762298498210706955100884671657979954282034170543316186109124360223426390126927739,44715231907040337174396,2991094064390740015298436865919,24831626732745002483286235950716317303575247721520275376808160841961010340941052419969,190364379786527528689797573576860951731489330012034,15420195428745250762559648866499823385633768453397382407757457683475667834155289620384228890353540,1353055303008051119527581020855715185626376378377838470,89936666503,3248592836820578433420333686664,36672854840491326993900829864468361,297767842709465203822978041957615837066,36348603708474949729382141777059724,108524213413721317086845321832059069700108953165709,2297891166231496493352251137934,45600675622578395651986,126832664939099763261073107060762016872072291937431055881267750941936657398497007539494806,850780496270947030184693009000118460968403774504092543313112047513,271180036964486970131713954659473039260,45191149905757299415808976963674013,271180037053621070811828468729099591583,1229735796255624073383641886823132008969029481614771314414756609454779831757053915027604231608273588363169,108163253709872121097180715344840718336929064066978,40242826342711010456573848172535715,246687807762298498210639550294288011921960521594744844774421218951601753223713471870705572,289791500822561956476607513468725764005,285803573664171828623017455461854551974,350923493178663382704348382329758359464,225985960004859883121437423467369734058,3479275619725654016804185228305548730739826605,5486560503535783591158812091441884316251037614,5620457525548188950950143414262557164762898351,47371563053654512607159,41378651200962698039232371055108024,26773830569669425111255938305728441,334986226650931677965469249056102162362,2550371931711898486229430370194451577074126360962100469694,312389269266093624316066273632409296831,171152563114692036243418770301398226628950175732953320172392914881,285803330275239659693887766500092616642,24831626732745002483286231129828594802512345420084704175495341499798394363081200672712,126832664939099763261073069208130616806124446466441036586868959454262616732980348466929612,33103031854804450847416890883317709,4437085405367838472087873822670,2285681198112232488556125447240684473215875152890783126730960118911517196090476056236797632463,33103031852386599208192030580416465,36348613544294532688310568200708050,338973910638288843731310175021873176532,700482399175885653210298252422379993181732085902188502,960902258222614629489396856794640301671396597836128217,126832664939099763813253284339072287283352632974241289937818537836431320049121647662473178,199442100303368767205945641526936078799332978038499029290430361566888682773689686843367389,406205100536751208036177699321105024451572090913465502348219956449275201101793,8511596062155614272871185914279497955325864655789183214364183913016834877970126353589334204391394,40990090186672310386927116295108273004177048985948530944035641404932491555862059878776283226657181265732461216364054966280163,877118412492851883641872908759770636015395602715381948600855666664,67097755256545036600588902874968295687077813779046640430194667,3179084428597937832759425867756,30113257783483703394853460729283204580317357182750054750747493006327596025784374304749,571203542558140747602719095085029065259652201663506791584963207584035125631282859527956585330382149689326,2020867018754834147282391538117648783408570588340845209615675378156796068508270604958991556591,2384853701186640497259070895766880300769264,291120647708517916223070984791310147569,18418537597247869988723923753770996,233962301564917944548577174166419578869,13247584645229734153758707199827817894684762107,25111423198109535113332885581654124277511383157483258131881982,4679299420636255609190197172318137525930518459469375536328729751232874018683406368837283137518552030568882175]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 387010505555840896830798836421784673157336605524779358378200720670072332118554642226474036283286261009197919656801675718114087644701539929026528286086057485022509415616775840935097784082757544545698880566912112806130010356169826748099547153857208749026802955703556670714963494261892496219655066322866544882034471107770149256527166863504841359791160313797504086153954398763596883588635525283465883375228664746245510416156191228162704266119387636504484915849473600801522518051945889396467913675678725860106250488330730973634565933988027141193577940832323825655968449008885663356761252671193271591491633600923400012453048936850761184062729929344970175967545916542887773533013021441257049780675490243992943937475073141511610291438909489174065066196078839607987003669312942899361371740937361267777709985024914102820210527568658570814980367613461378179866477671092347239523713504405920762173347206857573821611311240752048267818510347195492724223997896968953867193532341757040946752128223639436119800474287606888327847114234401568699809811159770435370299884518467121725530494253023330198059205052397407558595082912203048042971576664247995827293851328617212395658105792004488658577415417338433389284648461530081887195386488527627894382508707494414223274646649735211483811752036269693227787535433419710193694366100081172023611043261416399706961935769389662750435852737349298583237023760266831738924743819174361617548255039428662053957900703135146164371765309424748639153992720658668457931935292009270457151145143058172259103838420306021299362071875754445288310693786649857953829423646439882141262065422095229441957195079912876467220618616785052634967713926191965710078743226406983497448049844451370750233208397238613537539037032859431383219710851106506199395363659894802980021015101846216662479370657692748026144294714577029444422884473645395764302766674221691791213138321960686120365399841659530358702940274312885343484097321542896254724668397380709645494968209829509294140028306044608314287873972570355808843517781562477088421102792920086291973514597634325326018883878726685013241628171752494140631557951531109079371498550920025586522029354311790109487985624894180125628985788725550912054987342855276611479310189790177627604927050433160164320037146972256457359286636051790822854149485113380519141625208323248846204720873403779692504453481029584977994018025142104796717480943277710204396248761143844274756814022180580019620472347736960994428399021928903601030499210022467238938725672633595246475137101969131226590207587479025361903204021760340548080563051159924272108875202543673079414535621155715626280267659454379308233694515780125470339186091829319890586400547327958160529438869220559403469323452173727815461548742083875154444830934482256762354357205577359105871254570049716331980796538427849409457173855547772133735804279896565401356719222137891677298520217271661754710549988147369407361177404930753680074217654486802887066430422491415232160371395898126091040225794685563729863812124457224877607568960842388165565637033107369310588662387192840862805187580300772520661719920601835232443711924326886125726499131692526187191837723349894099025284568318962718731685476860266900771889768016867378248639397935971534447648688274766024652861343793193413996957686001597413230335224051793149395095882574882131591633635360881063004810166156206651853676139828340707772479738961808865899945452625032399780133349891705)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [571203542558136671043725240761490734465409837742609610090049172250121718444034454902135285609896823857152,2572472061417549924420727775234531445439988190575937112526714309393636817827221215981365718451270485206170388667271913476,4496472679249391230081975820295,2248356640289046589891889733640,30173966186365757428319693913282901386945928748693802611104556220822789513710295064585,246687868500345965244432560805377048684085989661850008378720476360772050551602687340093450,30113257783483703394861688855088386059556917658431574659732414837981815525172139433995,246687807762298498210706955100884647108116823892000883239115878960482513515007624844058636,1922010519275993548615007686744275989667854,4912454388718646845140989648912,40891873363216485354799449295822865,1629755613732527968778017623796710659457980839379215457879052840648005548669383502020058980370,34888131550802225155689387042218003,1229689590450555690388645025307342073996591218091684494370400465935031824120288911258514602982420925292564,10794834846150292915297037800674564365531324439,35537188440981190927180290747736088,999834471996911155712320305232785544656245452922003482,16855315794565979314874150524144968935343203857549326586194428005751893120364114611897664074588187,85508105368150104151647735891403807691071281012765,4549891071638355204385110300131858758770991134,1508714005135660851992051983440464031559621441427513375,107069505615490646057029528997785546528875578533956164713029665,690835867516927591027404775256269674397366635196820819916476348985775767999031756981668008793565727415860379747000354,106261328512634464373907206300666037187152706140899306285146147,370020072650089896966311766505890053247425220705452826085889461446802348089381,2060145019929749903983484870694,1617136797513395282441248437478981676146727,14674674404379469239460428492884139133164953640,14318020414759203727827894992865140775942463529,181448059778648693757498328056246411306,1043089252548195975933257445749940690745611224947107572102229879434980433217883472414777024555,4415972265571236923769334239126186433024466988,150108592584296348924395141072003178627184952619220510071086552695969998619433732877927661352372314157,36224031551856576092675769817607366316847058720691598761213895829276958766,571203542558136666567633958221085322516458345665260170829181803138179930507930181130483303274834238218288,28337225423931683938354,25800473008111846123168991139438643,2384853701186640497259070895786671510069300,14901702353009220693013521745825452662767224087722094477155623351569664289821188302750312126656412248316881637290779795552336639630090294,348930787247542048227791371861170954295,426761587546799704031469625,980554908393378670689491460156,150114232941360360520464097512921044803903231537033987674498166937552149067545026426341496954325213247,247185130998708284852862337349030879448976769139476170076631512097739196469674469299232835,1747759363501921314341154154637757568360518,388070943804739122054144071,2341312180539643943769288318294293766119496,1829385139413307605231993909645766258205427762142445101926901288994913572435518316988064342094,370205900027974678770231356408006352976,364888988044835015278616128166884974673,1005715116232775269332415018837178480955495237478295789608650607499916390876950055028508602267650723946581,4679299420636255605116125219686224250918458621417961635910005563773738703342537978161977295781520803851509848,126832664939099763813253284340880337797396312342711780509632422500752915536663593319047257,32291636445128713828308099138691162,271180037271496099726842235054797365340,291121621264178891503251272660145119325,4679299420636255609190197172399660585722479417279369216256278507721266878726424853461891607567232858000040031,233962301564917945138945061925138473056,2559086912301887650048164632692562303066209,4679299420636255609190197172318120335502052167561245072540083095761520989401550722822385041202051886287528036,4620120444983294655953259795161009443117662039768801512786509370636202930248921032402530245305955776009351491714587664485,563979546506749835931794408588990410536817645648386793201627685633051598853271365882131432745104188920270049545134182,271180037271510610378578591142101393512,30173966186365757428314751373593271795778964227478087858937825626580381147395524042857,921570136133305751600813874710610552516452740425705903163069571178,194757403643077101867310871854712102150582258802796,348932491227475346269392866984326144110,20892646864586795759316194190902671780450075600534528195666034,126832664939099763261073069208130616806124446466441033263312172350814493779141141982355572,27098388731364037204317985048862837,196734181541972067974628985725641662582,25962752094399687247816819125559415,36348603708474949819454132448698488,24015393153007870083274670648598651,14318020388172696730525442357800960131483148416,149014967221904842962171833774796479607528319270152020803728531335698906289096778819127319412195369093,35537307324328882912408855878770823,5051103673118555361937637220499,334986226650931676194563805780498981089,8511596062155614295119549095564526623576392937561423357664933053447595378034432017354383972999443,246687807762298498210706955100884647138051300427812436809763751704177422323600435189293332,291121297022968533017237208294028419350,571203542558140747602719095085029065259612703728048840075707761244103529222233135608073847936617960349977,29207858387111308275094698394394906,3169243775968500065764688535836,36348613611995264138558119378985248,69726994941178792123316290847510504342785975566489949629945640903695319018751791687215741378877628705,150108592584296348924387730378291855589297597621299284352941744653451429851167081595453939305049137442,2373975297808347677849115158994580443406628,1229689590450555690388341431405407752899530153274045631014576506316898376494305365399587661649226600194342,11525767355005677210438090379543291297981116554858795245864,24015403004543045903271312713064745,27423036036831769076487460338377003,380176407275727795746611374063621244163412610817040684,3763492480381030438511077400879,6862913910257281373147460091287624008468241016255622763492913328432902020159404799613832717839265485910286644,25962752060549764190503218990457142,3248480404210452950499029426488,334985658654310537019091834345407390011,334986226650931677818183599426451022140,1017796326450663813898155357799849828476367701811503423,312389269266093624316282446414523081025,33103358709663842742498945082859842,27098388734991847698855394204131651,571203542558136671043725240772346242831408231063569407893545783133500838393317482198520179642737767850309,40242826352383154955397185897144646,1414232148915392923514322058815015207769468222243798078387148435724551784385509464017846809799309225649128016841492840169746047541577,1484768762309636783098804099151769135149349674312704333,271182714549602470620318939583949316430,1768274060123273026264320750963748867098943614994708417018345071358369994027369656920820851023,334986226650931673685770576361911230800,38179291040248540931310531195720732950384081297281409964632837089650501752028627852294041796805528418150759642308891782685010,334986145461862468295627003542128828757,1229689590450555690388341431405407752899543319118309500454277806055066189182153155123991098293775328780630,1252389994361261591570544992900283451416922,13070103765463135331502226614322835946057890073998031692125,32453915510861569230414072198472031,26611551472500956498200073198608737,334986226591503298392764623382986367330,279013818128934629950698907133872616338403287495207488984103093686391951967063173959688548,36348613611995264102502930590769509,289791906777793382988576456890967007590,40891804034950016671849786357064040,289791500535351403258168309819045749098,26611551471292030678585439728968043,334986226591490000060616461312054796652,82376709589043544195580564067084547254442368728214718211295800585261655680340667789977437537665801722012752060781,30113257783483703394861688855088457898939952678020567258644790370692923209780242588014,36348603708481443163462066356265328,4801684889686623855357327529775213184908064339291386808362586496715607140147267933866550094751427010118733873776037044594,33716426880364096096472101437446557562694078967582792454957101507000862095405443477764862205402483668260372560968947608592762,289786876145964189709578539635391996284,34401432941222658986463332766327165,22124647882680956930410182475853566505924338047,246687868500345965244432552577250654970438607308987023231351933702593292610948051928260994,5716005690453829319751669583890992020991286682318737621145256043422087,334986145461851585454096897308658246024,334985658634516796935760783291291804041,297767842768886324823052404841415877002,36348613544294089822331009730650508,181245115454917081531463333616715285807625999393165,343615579333458902830439810956124037518,2971918885460030543891157646891803107382054955271053707419566230096076672431726992,1486422505706690100470352123051400514085266,2814902813746090523622507485805807757533590,30830530399281401442425111318012311,1617090935334447697361250998844663466664349,252563705030939839641123597313348870558,108524213413721979672592350404514196166714771743139,2941448302810872348767730901412,34401264525765547826800286557708709,251166266672552209239203116598662971314846686634323699795139129441226410590302649940615594,138080115355779389380470575404355541111690817175678556178322901404369812806061985246090481541625684401,32291963279435481220114134627099058,18724471487946835064828868529562816657962625886238968311403550576667187165759033399819640307982776,359061742062713834989265340,204715715834672573900997509266607874493,40242766921589124326005875112583615,334986145461862468295626939762938225088,1210126202607623835006386406889339954948866292088940067309598250231578520835702969126848569796,22534540419670414313154487146666947671279195044615326305200757180098397893586640024861271865151841047307780226287889247909418381640573398,37848450340599324989797891351454150113333166260360745474000243810998139075121956444463350814045586499630733645768137952567770,16555109654589660762396425603234169951340991849827909438931589762002398726738290923038445490971104,7283116278609139452106782095614281051516947842195527934455,7282936678689514770236921152335677202359260098274789532157,334986226591503298245154641979916329471]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1101217510871495151070177561539116625148921734593444562534502071223848316022965661327104047660087709263233819652242706097346823419542082366807281971659456728524656849395555897000152930155843115927244392249782970662005923103784827341410614877750617935750389329561639606074124900405701734608764997521676965059523453047747901802356138567867539540396334731444712699480113024081944145309064126525230247600944718385903727621456169347277929688368377674644465453686035334584925652620023998513606879724291856121691526353197802112259400437608216761415409050162712297208278882485186265489915115959924513692430834664873237415285889021169206883020905325409835213104108641189000280316718439700164810521650855472280708133543632617232346201152663415237887433022642932593200966439461612554652082564842810976065932752593910840666781502114899879302713517847635846607962290583228232703096374587735079799891094844307393119725397668556326424208984758365690848758550039956174689812425913787116614964743368450337291799360736755032470316345524953309188703596498735214034401766419848638165319846767653828079524018478911631254653347019820006611259083380468049801081317821306820689446510447093854395831241951548906201030426254343649836972753180574769378838522764101661418251788731097927024220619519286946950408603328728268505665098178764517289074640438290082779317224884642110890000181118992343444204460811098815022524879996097107535383918998723437649219631844849341591610684817067982006031969650278647266562765711991547758697844918413941491885860731944507220174784033658910042227496866620459020109810056646127937305237289997718024939759608268672123796094715794705087702783921903433607001409035741801808984899094886359628524651357527309434239015705405564995164065526714168057592615524395169311389944380012389152749657838903137750210353446699322876003378082818210309802236709387104557581025652710098219090595605213784320135982717719072752319148607998985788473951174095754988574267608439487584058642446465712480949381311538784818197708450091192349999243234254598101492353087876871484847336933349766541243266210769074837640130971757357120273572530947380024702380970345648365258993552282196497309021346777600570406707021986830653029941085040461114502148056102259208695555549546830818494229101131839036877064031196695982533512982984841208170541228867188263506542619250315501141251609202511779062363422423754450593173709364601384675522224115810327153072340148483265899846293268895235297358409571754443156465684610541196137726920968592411801454043408790473939159881150594511441018051418924034454454746910053703340250966133288606191023972640830548838408131961619648115162783327086796905145213528982141267711824633518803706342372992328717100331758078261790008730864841706421628019958372424850733166998860428921333371148602415167780158598387837456962773620779554123713966322761032860310895669415248740389924248657655723927965178761338826339728424827659426867848479716602359047995110299673886573762092100008834566840223158214665644081939516534792415187386898618591396878821400386842585778295706995282658978772065196420843449576985911074236848842797086348881745807098406344353301743278692186931305033369615274338310830977355919176227482835360779178063501510111283261763155554782991326217806404939378582192483854793712951690020791289007385294044935171430387006193934837086024936842433083760231686441465226617088003059753046246634661212998107315944604023639276819307563670643863549484953090225491748789407809039381372749281440861703578188265954684958716108109554115421867345128)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1110994602314944519909797995426679199192541932596767309419472067108274796312000766756390043082425821668121,32799430912310221409547775268586582656902090798501798904133258952436720540,1110994602314944519909797995426682070453851550291361830414800005254487770636359336264782758952618038502339,1617136797513563642286591249196367957042151,1110994602314944519909797995426679199192541932596767309419472067108274797204456533728519888088655233917947,2236813222498982473679175043901675928452803519683430556345412945469202254718490404571908416511]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 40351072951791492566598238143632794172247572531541075020299879810389086319587763559970073370256771181608492267215569331236306059186427578665959307389934644192315907749516049113820899741432050850310451806048063573231906972279417142099892607466291903821905149537441550458385663147936569044131166356813918850351538212595805431018098634280619071705882658115011562356178387859140616564242917151886123256229807565437126025217199467556780119748877071371530817189605137467669998052598978673289982999109464579071993773855382650941717202645816028298699002098357203718699601520861569519571245412982561238436391350487050125966824943177237236720932688467760818461564796511370236216924233191521495953916414590292198546319005438265233444710497150885430197151818276615257379271959485862450432785598226125765592149213124591121908719899269799002592632300104675500483900384769259098963736484670065325400256397304445526056317848728992779440497650550255571680192033437533062003059858283602702390607732315102558224418985001161370197606560726915057240626827648742433528393635068176385369634763227558286384647801515891395768472339393246989244579095960134542992884048281912247570585197398780724700239850140415690958419148354680654607843457206303861823457175953842193227194978024985008474981700986137701764614851435518232397857963485578681434999811886700852074724112061743416570995069856168035879440517792982518445773049206559119237005234331282528589427181032627559042185656270124760389032886270334498868311885294728218104915825023374424439012534129218043180900373368026995601940122494790114577336317015558649288739518531689994880009896923635233272456703578067040537499330601046602253982065834183226973633592918710386053408633356392667656169215524669127322477015401528030086757427653634881975104160949275170221088400832341604600417644450638916818417599318689461704255347999631399053722767717500494579305612924069144753061841750198988613559834635358624022658170183036994275755713181087897448946842820087416915488022366936367153613425443898125216993266956222810471049174043426190200812207608741997321283061828974216581383298114783163407732707219510186326652361564110160478290565993617199530203395379441776847285824247114887354024580058716673015897547598213209312981001799167817634142009913143818455455110609870701191306898946555874147630821026981884095490908612217184427457672703520160363459377790575750283811932596104119624474936636174812648721948293558201742933958711786448173776426273871164462818213465812815873552342608642300665550023685808289297268893057807152747984894474674030222742386560403704053352817926419215524249542303458786158330916140445568578505162253886862493889066563603208454931318460546446161151813439159117597813603757595112871556514688737342621588434603849)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [335650272355074410770310516818760705043,225985960004830868458990729612585248038,35374374528327423139978554136732970,1229767790437831088944631903627361380423981627044009609657970381530709179201126317871491337606992068257113,1210126202607623835006717811984378758158772712664903835616603944212618569149640879163278730725,5051103673118609405130481051111,353595011656118440685056017081438381544,84329412658686419001117731048682141503939771590982060525316284337330287734308849165461542804363624716837505738220,289791906470745565996116862691509183983,38332820853852205650100675701016360115471975848430410490763364778249748653603201696576374697534492737799419176432,4679299420636255572522055139284223646908200176810352843110762302032440021191797052386211150433536244245964273,38332820853852205650100675701016360115471975848430410490763364778249748653597884541164702082188241409506986272242,38332820853852205650100675701016360115471975848430410490640759140996753544540280970180287636298596533202254407155,4679299420636255572522055139284223646908200176810352843095795793578705266002738509698423743125411533489808884,4679299420636255572522055139284223646908200176810352843095795793578705272648878468811126333078046150777480693,4679299420636255572522055139284223646908200176810352843095795793578705266666946839586931871764584814969202166,38332820853852205650100675701016360115471975848430410490763364778249748653602537488256389710015644839454462551543,48102831394628740762749084677384906544300886801824138220408512218602921791634592941908142013384986584457695831544,394058394784798644328440501677137154410912864680543340301586532109761643770805333923598069648217830678836645644576249,48102831394628740762749084677384906544300886801819201304928414892773219539619829962884455319241160968293371192826,2743954517935775133778099744988542842497378363067996982084420286460020989868712932378966203936103321765305784770452628987,571203542558136666567633683994656206897973654395795024791967259958338045166349915734670867080738712430076,4679299420636255572522055139284223646908200176810352843110762302032440021192527298364941270833452224564274685,38332820853852205650100675701016360115471975848430410490763364778249748653602537082578482239598040834269279004158,4679299420636255572522055139284223646908200176810352843110762302032440021191148015278894296979969931399505407]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27532972937096001836715900569956577960795545011351507346680805426085690610017051682362723964384724503334696105445324482145305080208590670087716983946434778939912713248113181253132543763972254505760219569733114194674695450015150567123002511303494185595432041091241297250622588935500508554008691291569681832386334297851550533167807592847015344477064805813198302490045883183806257256829174307818195580049408069834138858661463488064756052544300248276065525744448200089459003498805270070115621317241575664022864922246981417136609856291577430346814686895279410574849361125637782194001928808541135162877890792926111199992858460392448193694488014584020802248716477021360695115565656137456227354978513355239451501917390442381248652894940055558170481908865319322002743134815511458059350811874683179031752037139083560329145623264716705548029333479013542955068638796222375193597047229819083847644050190862272367711650414041158604273068081765018154905558005743451908655780833347943257722419372359010302856553376395717775998443453955030718290199389301692261408809428637306239749725706041249167568802584786235375537046333124151140193784867784586620271052752583091485111735276345395690509545517728200118823637713322842403398957210895627320101039061303891577932475054324770198867386772472677036288887087102614625951153193480398206083039372482683158991726012259648556633979758991949877612985462217963665015227916480152461629584406124588441531919771072982414209106181148995456746394082875076801262821149572481081693871256130394997543081303613325166707068026265938031275964962147279703991293329762350237866073208830149386483862737778956083563060132706861057807431007188489307800936411611459684546793382326453738788456266035107008811057364229171581550960368693679933836488086954869237261075603209381730545494620011728523944243602739381497601686351839535161265282690116915105259307384121290450188242397206824579872228044440046852696430022194873687069387587817441037357172822530886546246743047173876526090028957291321928261705207373422880957667480053867266247115824543372065343271211654787426594951202653657744341185780835464022672137149207073052789035254462476933946689265568926942203667368831436606064148646236627997996209268255563988775017533526611561856018723984949495759530942011182964089974524021500032004157618734625806148814445907194079107830282259272376299219088206771669144387550224871584600410426579395618583957787533999982620835372477524125493685306705439971442816733256435469108214732218411454048435802781321421649451616843169639941232045092435139022283530061271022116917480231331437293245250131563147144214247378084400080121726640348161138367809528970218266336979822507694868298078057826007459694187331256291686986119947128729423501552244096034534356657405338599135089704730972344963674491139319377778962499601422677455578092353393594365065610939448954881402211500)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38332820853852205650100675701016360115471975848430410490763364778249748653609183871594514136111323490442553697793,4679299420636255572522055139284223646908200176810352843110762302032440021191553663470965707038941596186945027,4679299420636255572522055139284223646908200176810352843110762302032440021191715922747796248603935278303913476,4679299420636255572522055139284223646908200176810352843110762302032440021192527298364941270833452226980193797,44045426392711730436716430035515298140140226235618259835870814797060371793659672701985310711482928744637537525362822060549638,2743954517935775133778099744988542842497378363067996982084420286460020989868668330888569061560181835722078792258435524103,38332820853852205650100675701016360115471975848430410490763364778249748653603201696576374696206291135694507189768,38332820853852205650100675701016360115471975848430410490763364778249748653611842246486160950339136702276131989002,38332820853852205650100675701016360115471975848430410490738844849595894431869468144141969750596592911844481541643,360820133009094495737580994850941322364028733322184784575453647414356670456471218470597778921488436637211572285201292970411795980,38332820853852205650100675701016360115471975848430410490763364778249748653603201615446736282927811042010414032397,26611551483382321892399853842048530,311059554472669970953502654434776851987,297767274722768139061941833841035879981,200727545010089185166370624409654502958,25962752094399687247810222055794223,34400789156790314666822140180997681,2020866521188749297342774065160438854414975736400674572595728029663412500891317866547916482098,18335227287600115620690967708772207459391680176309635851611723754081263603595429914172,571203542558136666567633683994656206897973654395795024791967259958338045977646297462295694955816180360766,30113257783483703394853460728694672412174564795446427291189756659223874870536727602751,4912447133983083493438234601126,4679299420636255572522055139284223646908200176810352843110762302032440021191553693186364419237907156384720551,1406950368939949107073995426726954530306998999320307490,271180036964453118732862966391112771364,2923872924840597328651607569360796778833701,69726994941178792305619355238115425229729990297259329908715128086244052801828099999187697381085914918,38332820853852205650100675701016360115473411492553674541591813425645932085051365296538928544760699078270966147068,1111009639697068497835985196100663072549576464127428295877489254031714840814055983531318712296735078000639]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 225762790041893210123338249701005379428650658473131841910749057119033986849673678489486441043766527724572317681160925615119669298661862680576406879507701112231926261019948728296173658011142420024716739040085150575724609485563763100763661100978802622560171153472427860488526281075091037044611479076450115848014326586839138111252422865425073412401234786583741083739574310260385578056274230732856795346938155245851153410682748146971834027232587907610401356693938183038640147653719811830740592653007879181646978944588878936648904641737220676204118872055630306398281441821471940877986601480048562031840749570015631805581598405034427190069401450171444268759249367763972264089263662686339376942326516142798132478498715157851804401116019487532411800379522232285238372786596065674140607216446144121283921844468841502910342875505256116142712306315274141453282757388162163477232935502316669935303145962196343772372559704242309860748546543903767281638256385254303563465166416200259753651938018124952675045633949942100122647215420535148071722112929161089160013754526713200877974177243375643318580657541146770408130309584048846615498731377704357631307233768152100023497050172582676263053707967452097098272635574691058694970707069681810431418363887785765458045131915651940088340625833278678583054870328799113877965599019011237079054035736548089879229730133642682325359494550593429522108872282197085669768878952550722425519303330033907441077328589232033156781525967893280836743717857910789473881806794332842155200428564494699604906578915950685287887116894684753621940598108369447639011110829227331230607674294180554649452004367336567211803974929803669841514913193110214619744502424942486665928969026712982911502345200157868816663289416697722104793729085789957002410896581278793625943938426178095872590717523802520900916482522978709575390283544370523438412245017309396510381900869568018548882915222780178480671502988608715528153575494134458150425945509599691802116494623665944664302090133230721157457707297936870004857026800067122811415479233496689597468711237855603138416993218013554638313056970709598919454810046777386198980333043296278913918082582004713383084481881673324085928254359685754402475732994115391858248813591561556033141384486963227776965676307751912778641639331588871665697838722556592001877299754569305215589288932547120842719252731861192354262474609131822253670339259949946755734287271131113608471449997142483754469233567237917331806418622775010555536967730270973065967213648913609728707899883606944159105903348018980307946929545208556963072011722418527485188077922386282616972121665604783647316711309750036688256707643103924521966285507765721086496936203610110133939926882921778666841445228493684689086498269994628544456620347629249397854579785767970528214301456548362462092748470859189294117973451685270831314610101175739608583611026861813513892449162990429776053490759180832955653150286174490)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [139453789038645557236302882893218013779563480229800567715444814482017299548082691868382286896382257154,233962301535207383162880075824964315424,8511596062155614295119549095551017029553578006629538275438617502630096101132634535809404975032637,18724988895084824024294781598299046461179818736216584939175038430058663605101821215561157602355522,334986307721145343909444280301251209543,40891873363220765035453339414571336,101247788698507841154367541994595316036013583491739690013043024,190380615687367569059730248844073753887721306302805,40891863459698679865002054337177942,66264523820229938293087,27259962848027163821948729179441342666522811755518002885630314158645580789678838557029,13364869760195802538687778451535714326724118297472189344102,20398331480064535936717276233166196707764616059781331817207785455413307724101452821020941548705207606612166925321320664189979637967858031,20398331480064535936717276233166196707764616059781332424365937496549226201478431423727559781659090292284686294109747469093284004172507520,4679299420636255572522055139284223646908200176810352843110762302032440021191797052386209526957917176103807362,40891873363220617479515155763833219,4446988934242293590981405944200,122767958524508699869701807047176464392315497833048843196757899452964154087419879450395212692175563153,223313615651038526029336584628575045630560449049969689798231955958971891852889691528800661,4199313872509557935408318425494,23775039039284600272171848396840240364237466017,1039013191181105257918845936801696527749739336768675087223865562035004254303823641453765503394,362783067072757634752338579942847059006595846663850290833423362446307777489315,40888108580347525086672600284048063196202790186822369427746836637518038661437853207615838657089513000243300510116,895967623866062863015282531573568465247567461289809282430596216548996414997310811602901815516716943387045,40888108580347525086672600284048063196202790186822369427746836637518038661437853207615849538159921433236127984038,895967623866062863015282531595280586461208953909747761701287656848454185137597771765279682054825963530663,1747805223165612392653747998189517231204776,334955385490206925510021941526921733703293257210448850352102085734547772714498893477032467945931153558341918650378665,492563410275784842359138101939929877073528363102596783080158877535087249962812870774181701507138133752309360533547434,492563410275784842359138101939929877073528362550430097289696493367245650260902806816563791778990146797447822184655275,492563410275784842359138101939929877073528363102596783080560710125866612948585296231476729777556436100058878492912044,334955385490206925510021941526921733703293257210448850352102085734547772714498893477032467939885196222637871651203501,334955385490206925510021941526921733703293257210448850352102085734547772714515229026514927452673774190584265837750702,334955385490206925510021941526921733703293257210448850352102085734547772714515229026514927452673036158678536730814895,40888108580347525086672600284048063196202790186822369427746836637518038655993335336900646000406027922337255500208,492563410275784842359138101939931334127074199064675201424339557541229394588388614462370679901375955564623508711516593,40888108580347525086672600284048063196202790186822369427746836637518038655993335336900645998339740351514619783602,40888108580347525086672600284048063196202790186822369427746836637518038661437853207635661413753734070422642731443,40888108580347525086672600284048063196202790186822369427746836637518038655993335336900645999077772272639573862836,40888108580347525086672600284048063196202790186822369427746836637518038655993335336900645999077772257244800461237,573444380992459056695314407455294650968582408534825731146181743281476651899041954318007807694322563918262,40888108580347525086672600284048063196202790186822369427746836637518038655993335336900645999077772257243726719415,3307908781126934531351048038840,669741501052793603087434263608826733373881,289791906470745566143690815281185597882,40891873363218994148022263297616315,60127369418430766889543225334464096322452192694144298985558639007524745847843570586066249582329989550323905178044,34888101789465955160890588653889981,289791419692917496797961727574533384638,334955385490206925510021941526921733703293257210448850352102085734547772669897403079971221656814792767071268458572224,60127369418430766889592115690837390012851263173596856428791545764832552620766348409702591104285657658904694335937,334955385490206925510021941526921733703293257210448850352102085749514280989833121628291772941418862520178928804538818,334955385490206925510021941526921733703293257210448850352102085749514280989827677110421028022483134243417821320161731,69726994941179290478847545786746712067828637898377289875073251592482861726245148573353610841893022148,200727545010089185018760643022959126981,69726994941178792487766824010022544688504028339770932167639618388095929839115710317174947018538658246,3046582858441140183785227170163829992292869892914535904422661860427651618569632281187923397693028759872640134597341981127,43055799326620563863968986147641426403291799766892775996663403792984820509055852086757194757821796773636883033803829066967497,24957606776349820385568580977982095296863190162755878129030445960623322092247868220764689618868948296786940775399849520638410,24957606776349820385568580977982095296863190162755878129030445960623322059322427781312280530668176701471576116219164659657163,44045426392711730436716430035515298140140226235618259835870806569135335749080959285945306722440401084659544538499076549880268,1676260545301552901382340618968583327043327390255229390,1508504949279436752382331305696221619612303236494727841571748229240083786575775649781661780827493940291485949713554827478737652656591,1406954022827841456352224805085009392392900396649687504,20989287219498662785497102579969065365894300135786100416878918649311324812154068260013777127048188831805059915355733775868030328443611601,5516497791230301218431796685267,22124778662765006216658684368959953013367548373,157801685569310737515067477676747908897857793530132072569514226856428389460171376592981291398121597305056306948583474558388282588036706970070,6053057676725734660198995251660574833840033031828292572762481281673693,5003673118490272264029189000867709106955191344607430235046523515902031395414711103388663617989047669721349713729840851422,67493848460335178100170195238085043450269177529899557371837435554331198043638739664116959120338323607654615853547,1344008603278349564769283295119319891658772139160480243,1220808805828762808090806050728164552142492447335553904160475521817190793017081722187370711639613599295989,492563410275784842359138101939929877073528363102596783080158853015158596108591137040629267102191195852483405595912695,2902226445225260071806911872187109113702909,298447060042296469921267352252467259902,1829385139413307605231993599558657944892946658618458310918679687456898078900534750283670759935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 32109505869811130288008397045822262844831648772499990119109662949118860833787996355607989375112936307927707526558944840642352562844955595521377321691648768279477519983076064857704862035674312334553527673671827148008891104347305313775218355898403516618068962851542952158547137344074489270198603189225454460545542494270997471927802706661530063525625411489753531590943640612203326735121780349822342394458819720018390109246953410170822194953287512068898260070589315925043904294358742612430557643843242400507884844677106988107689455202098109687214685916133593114590229889582822390291507801170443295786021812837401219796709273556921015507477099889991841205730699054058556145502806374872175335913369582050249014416476949965300409425340603632230366017364550034129823541842698114659819627173349319076245141538428502617888744428512263255976046242632379367481783526465517660924885965521179579436950660730137508285433857282190150958769260193870175353308889332925401238156824551454891302089401784551863285301946212152937420248688890342189844503023258076108348265691850857659076075217537071659246349525007159366249414498797397616836798112944588311299733689460087951407418929421395872969612417175583348430509344205291118235985007144169307448446211823207064411231746438276770361644509403512492816285495889559436718408140543641040125617119355901674795548207223343695735882187950809239898024031327819276656859381184712092144829067845416984202040987036607439456632382931811126868180342956393704729990087165828201791183239682554477231051805369487411554547794430547053516221572450785481589227790413214723566691773232603902908096187123671513631595596476550585354052979059402615848601080469853440271512627853196745630359303444775586144180622448408585523388917598297337297519122055602748709083987984211616163804249270132540991899838533177637560077131513909586714689645628816926529694483103221645679312342282705727437618652557492565484002347761276490300612604588403572786742787651677326593534222931984285098013912069219466284894184021470215934584615137296190796558733532935326608386958727354138156762015197837930825527249632853836090912224598612925180972109959722920718766538044484869150307022555286292087574884489423911772482878116152336101838943231719308482661690908104503034023655166051846195663916544365739606972049672661473915897468932536730985930701614283925771315098142732865668703585953339764192040834237442213955192966356941747221251769121311001453817343447124037759985326119423981339914816556173681315081065527789958484800217454837477273468828900261410062727571812085190684045574854925184520827640020387412739077717573868988842012804333170600987255512965158890658741263827583492003516758085398545636444740954590738506080536003366527724880067152503425877055592793288467857406288199274724915629725672344280412654330806369312740522742160411698602377926215053696398590496779852233011582738711631099390337920883504771316787646405090191887920005957030936239316800058490023689955451691762214283009971092846562830533529832898105448902205684419080740526685518384744828256663387061143264857723417501765620)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [40891873363220765341768491141442049,34401432955731096933360189470583298,36429673882246341224712476596775428,1344020301090431514418028468696062862559442748269406735,40891873363220617461566728757324304,44378637739921619778720620633892534883957628221922879494107686888566657040906315563587508960841997604429346443832654190193170,4529458891952041849027218088532687955467232952051619116312878983261034288058923994061788077700305614948066465959957867028,22478475410929869895910193110946142965738523550253031277235570986680491949004496342048485825894874174028696245683553954802252,27259962848027163821935558312515287770225802937425051386536691247202210733664987687540,36429743250417397542184944131648121,1005715116232775269332597203330469596301848558248336123467840712318682350284143680265588179012746320391049,552897732264013888652940382085814937144161549058733401178853627809665391561956643621969877580303381227995040185428967,10275984783028175352023451357351858477362968631790357106759468302575109876293665427265949753607080287302757369,516027217964941519097010145310472340114123493632543120999889128287875659005189668012338456140681548674976692772486237849050914413753084257855418512407886852017610664959]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 22493853864498905329369603950087232533335553041972617357392047303696465819980490215685607737074549004841508105784774998118295173331829464704522962036448065841821383886646783019774727917676630861770106736623516163426936708806484821155009651029427577569210799095415858667697059605016900538663576730682258277761114021778330973479121718199261736742478294365076498803186020915912475568503807321571455238470097057007454470354332171894218450535098073669362562211100549640325552663204757644403135597192917851906934451986213910882409335206477496185669424507420468901420611738514780920162869171949546287655889323553582851796867735878097242870044306032519696276095967213251015575007830776321769878806738669628999994403676796186908286090951797205584480563599030308103026374908314179277782841720612229110038146635290866606685133452225147241218852652362265354859263882633022218861466478417634665255492655072009538465270924438714331837311792773904491722709332387626615483095864527275519654834961193043681587442450137040205289524786420330374156945404069786700653883091305459045574031075847281322778881232752582565408556975655743069633360797070804506624063959255832078780921385752317225634331737912341757906257761693028436968143724776638617800454997443108029557851032063203964334877288134469658382742920883286680467289578570958735615414489486586793325920930887611976125863097185214229140121754881334740890887670136858991199400203792739938644050798072453799176280934297090570563060562180995609278130734879634956158927449976917289272174582298344903733853004594446705123871985124854524591141139748218267274268766245007512356663156359914090798905706035815524115179218446398555032304448947369321687300453036233178208312962212094178124646135749447321135899124208118373322911874149766548436102063299183478206691632673670645079924901296491965324303132323709464106601561133232850871672769439899043153507635858829817136604687630733867155375533264708155913883111770524297767323709213461234885677187639248640119475190549487944763006973722656984368362471355705479884381020871359931735822121272085722007589599677526686637689955573172792389681866728148697520464917745837322040947829633714021236568346846542294195693046767122568741249136468988504907395775970036034123371836530419891233009749323149663153041865564154423657117559124633227914840720664718068535614719478793167861129599936743785704618557272369382373300332478140705891162083092918137510317187979335722940076197793010637370126098195368809182612357193540792396215827393223410940678047968379122583417864684589219860166020613084572133819725926670332983028183185614202736354385055662058666677395108430652200995478110352740456052653955818062840845927422615023247567610638241114180646755120119192876313521604370047018933571848633337047273018715921027674414576)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [181448059867780376586045707848983358890,1921983935365441814892974800071802889547203,1005715116232775269332597203330469596301848558248336123467840712318682350608691950529586852995645793480171,334955385490206925510021941531895573284819669194306850877490960088984497731290163765505413033241223465486136706706925,3560994518424211054723917920505120818359511836580368484190996098490460276522835925320495623105242706693945365006961978866,223313615651038526029336584628575045630560449049969689798231955961390038441859141040614911]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 577078291851340218126350948737420509309598606465120469412378993497936118584654281017721042218367977340099040566614822835274271350879433417963188350598611753485453703145198157659660840003375879487531275968310666625442980504991700673827620499942225674777735547178627160651991213315007825237166228786938926355455681435133516581555252471394105216595467389600885970021811738867946383045704202335778868721716557699290605819314677133717303559113218538527178567454975836532693325428314519109448049450929172698245883218563071676602011361672102912882823577630929741449662211316119329352321981693067903021930892551031738994483249140296774824768873557103572564126482961290421618380666814282381920458398795614173884896632282952924749016353497995494905269975504199210764447361831653067427777132386663687052832488275209709430475986122949020682288856581769614907239272198151700782639107690546413368570293055125474591089693567986380861047471417056459398229522419621378711544302974386520490409089252818852318042886313340357641149525471859609812726924889049190821082508526790060687486241969687072246205012686494568561075330818291113562195411237108632977467698336638401625647834593044346439819728512060045616615302282701276253049336333950759884569441350514388837784183024412760407072587401543070829944939037035446255691884337378580914228398715848411520812001905956145597186180647836285820976452566518996296062227073793037271809914064630071213762369017382337561418266474658435814973061410319353756936731707312936246391335836145049797273062245805403535614672792979062793614259285210663251377621909391364669305533307337548659578169521877622835356496878961612660997136104066483109458073513732390497624335838759925190227822414229293947011913793624441161677933598056167928853700638521428131895315165757834991523310508077015433705426669330829540705322413795671559583940010284135100850238346797542472100545806922905030241277565606756831894885604590480214906387701504618751868651992707966269163844074475031399359227113395601353156745323721847014954383942045350138743764701053075708239639779514515514084612050379519116057958981483522921280938206339774627260734228051920847438902493148877723665351141950786255789607952183234490700227931480111153623883162186612845441757055534139126487348887845690229250565041385767186679693114434299472529115050513055865284469572965592272103256160061675316229316308158966008028223710178905068886244405770636678583652148980162162144941354077916394466213035393930884289450631541992520152221903133343439524478667161304115152619408435342989819354280805936995048770555237236851763042299957876071320185580920774662521811891610772877446209649177411319852544800080536086735798038317382157468135902837768613254626034676368600447097621692043909195398073585317386326326441975476200698193936)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4679299420636255596967981314125927426866970515073032076239241610295211108117288717180851263243442489374387717,281816538684193284142797183596667252230,3560994518424211054723917920505120818359511836580368484190996098490460276522835925320495623105242706693945384798171278855,37159741609703309695206128017845777,334986226591503298244632217834930056722,343611360027686931152521571837562433145,48253138119926266089334011436975791503560768838509134919401215370926662322729734243970737226569229933759493680850,395289707478435971803824221680266642342321606532704942298347081576118146268984997147445934744010516186869795704123093,265862476172035466043379814714734522071,10293792992105999080774438870933961023011330683792633529083309862985253258349579773688150253295045063194717912,388075961733464935182216924,1113222863857309872932174059668368782571561613584393369375132370363307046530518507121925534969621902700256,4697656369090224592448015625873773780734627090717292389549520840961856732356951689797301133625569812125167329,3179084425203376624231562456802,2285714021688683974629029577452052737710249907222987173781700966228920112375093465610467061484,199442100303368767205945636582186677710406021870488385346619171455746800390683942737850095,69726994941178792305619379663009248726114962481283908832674912619114995644789527552270791122350092017,395289707478435971803824221680266642342321607968349065562397910009799034177103997225760582971481082886307374524641012,26044396704990304163064720864718587,16855580609242902798065366305588859573955702464604996720690587290843927777363122937472912440340222,64480939403810008169389178801941011169040745063814347930840842,38483200975587119861313772153542977295633757902454363247397706159499555227143029885608147226332454330135178489611,4697656369090224592445528827336791029909812040828377063003816959254941321059333367777643688984443404830224140,38483200975587119861313772153542992120639793589899809680464504329487269466327772789779349414389908764141677555469,573444380992459056695010843180759850651360544437890535561150730301897067686595553915296201483613278154510,4679299420636255572522055746479439110575021140450485729450881915842559665285147898902836796403899659955842831,571203542558136666567633758111547293728162479759218541177972088062163037672986816389995468130825816616720,69726994941178792305619355238667699771766184472094124876225628517139553644880525055031769062604648209,4697656369090224592445528827336789220658417711056443958671509142014075167230578366338400883591750046242156306,63734749182519828696601393490101323357694617727576921861701300874788265606912983205631755967721229613958871232275,4697656369090224592445528827336788316032720546169171769344394803794764246116173671004230190962954847769440020,4697656369090224592445528827336788316032720546169171769344394803794764246116173671004230190962954847769440021,4697656369090224592445528827336784697198553690639657747429424680692878804932036004889640334496332946702708502,69726994941178792305619355238115533102430767661138343698073410278755440784979735724412706157741846295,573444380992459056695010843180759850732240383434957113480732318876248773040239251489084254117969927450392,8511596062155614295119550199965275036515642442235185542946997380972181840867942960782341140754201,69726994941178792305619355238888555663091005299898067274593339244404741656903656752964869154509270810,522115065303202436682558615470910040946240641687613842009686448111124853951194912578137854366384016163583271345696539,573444380992459056695010843180760402898911367971985053853231280506065301225261099806694036466730677677852,9101173711791161894740791744853789754536020964584080152651918203168883156981158515713532354054105727605255965,571203542558136666567633758115165907052613239804217256927198949657117001361479411002886822212640178286366,573444380992459056695010843180760402898913013476542375059273435475247858575766082542559670046594026286879,74559915866081542866827722536591337386558633361485993890231139091667351094685414669961620815613285407480881458976,7890206442548404136607791513597289718124764054830473935486906699989552517347864660403987650182765668401786657,69726994941178792305619355238115533099136142886832546335109029518054018118049471579615840438505811746,69726994941178792305619355238115452219297145820254626753520455166348664474351897791563206081856515875,8511596062155614295119550199965261869867909550665989105437848522113752749882438027246395994517284,69726994941178792305619355238667699766826055140467121471106278573880780472967525044601323480020004645,4697656369090224592445528827336791030351523807024780950699432698500655657370088149924385906882850597093093158,74559915866081542866827722536591337386558633361485992885845770688849715124775639672375048495251002300378067873576,4697656369090224592445528827336789220547895406400839521868938770157144137769247493583625495573409030970912553,8511596062155614369229204612340130738395819201780914766658186266066989660936637003149189327204138,573444380992459056695010843180759961187141879554646438163538802639637568056242361016367999785566195527467,4697656369090224592445528827336785602045106740269129933509060127306695487297598756340053436401240236372373292,69726994941178792305619355238888555649924357567006498078155830095545883227812671248031333209363033901,87771946927980509079741771412190108301825476820957277972879932063567127148141462988580493948461625260,5890275649405061778483155692967985890002436928962825452767420788113824605516168514813695416203533060516458489,10589751614716892154378711377840332862067719243552690869093487081667708792046306863288145017768752051417156461397495175645226941183627436570695544831]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 54777711407408793675470354809472273559218551742710683156988170518252392584718219343726280129816462298295597530579530695798285443124199289655095581005006840537072242390443155262318494520822671071887834521401853522995119795807947506047354100789023041502668534206729891963022585166648955258439090331697928752593195559606814150314123127551170561900616279357343354504598150391185415751444409902980954389409032741943264398171932461820367075194003422887820097368468780619910473500102128824788298316872046260819467881161841942797942762775860487965869181444840388190739268205033768431037200369440416425781481779224598867868523266177147467537239170938213764648637337344999162885785219944435620261318697205815086396194637595877463732598996237008585736514235021870984585030608375900664993979067454424677544447451146399211936156375070140011258061317341361776405862113535183363930358152756000139286728849155107688611916937829547514796194132870481595947451000675914125864909405349862000364202675851547187565412099547143210297528298004887923900829235514379960198037770742635299226618912580651493623186195424684746030968701102779386327474868306853747328898425483611944257437118242802886863983124040966497153777660013764535029594628456527014985621480669534094373971443615720276151943322264950496082037798043639841760157686568854497392627734105440024250271331038187723944643915203087192627119228266922305069160695733419470505836492419819789253490711639823742662218490269107382804188874095011706275620125626111607988184520233170524603725767776775902111361316630486897061974127424564094019720050409251802229950998065629467095943072223717579920699810679635208215255832028396961456995049081498263399583811810226078605380009683345626968955819169532734007994075669142168466440826134541608216675774608622762905710977316933595482208612054390150240351861473211360923131204294410176729597076940366858239047536874875998853398266435821781691870433761156997166929010465162970829535964126025254108373897174006209174712050959758146083124753984861737492504914211345600091130763142489772008601427772139001745578098497372547767793130022040060444906601924761950848365485626712487528886590212518444824691279915251409025439407684681077151209099350661248614477746479781229365181031387457973937649021387591809806160686924863450537157361849327048642468478305304509521054933801923803312084160440339648583755857552822047077711189215132094592716901831295951873421979216871269247349533970741538789936116172096895537040039598371818893464416771843145400858195748725909077422125597562415173568020842775041881380601276530964784662414446489903502338580145490407818789457732587582298313078441903104854277978891857370739243205840980249802172019257209630868573452970850374424783365648395849444677788008751072136282211737782757765052337613772017367191366389532910094835007434716692945016266682295433186206579390864825804490667495418899758114714024258289186905458709833821708046139795031080471661387237498788985745099997122767574923605127646722016184752875624816795113594688280508332)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [18725498186902484097302420729915504875375281436027955182155426862907585835667088988277029714964498,10714348990231995737273165455589612829812680258034637010101360113923103715641598288364193555001732,16588582229752789037768703463260645678021057938680224126717637869199081202509879759195855358701959,87771946927980509079741771415392653436089118330137609996077785487950043227769665143391739982286795149,5890275649405061778483155692819753920172476865838541720782920106805641620050146603233189342013990593492005313,14583616137652441977823362218526039114081134244071770630077477664877773542278606990305391117214254607763457051728466900898305854366921186,11107034380588329374762305537416834061007860198,5890275649405061778483155692819761159165784142125410729039059122007783790883576193942372450948708030134465017,111511556804445564371089917646283245865102019983851640154782847050536990006311961890139322361717673919391739190976725864707281205767656389628079774282239]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 34655950780195089959015478497255211175748790855333127912668683149580273055914163264115011085109863024735356593447795285594050952031273779512813180647988941080931442670330675146569020988319241919255818968647011128943281667451100054664113879098464254512616265164584542255074583795139849344698806881208109742722202208799938668826635678004825128789772342717437768038234080665110536087326498619640659318081990952631855104303596957767007944700688838088625325158240481135324459604271004577665343728343431225977622047906407739027198752682919913212625903410049179473312202775512541279228794049241054006558743152179012752705112677870361963421000770398935295936555224427855753682035141303018656238568144796234725780493263323142289145335236231211130720403159027492326054079262646441313869057613128529730998515318113739235644933468656063349078250693858674475390777193062548785201542430554004433248215559208203679849338334816818352295489720147996018556097174446705635759906524968888377552814607163692224169358711800578977072647596423252485424146434579413383813956327088049652466309804021753893111221989840058944343180326721031294335642972887683025004657135637142955983712285304755296176516687629044218611459635800321058881548295661369884469789225263943148068445452349257339557547584340882561593678470144171280761695351842436052080192230281068707854121082527643291143198245277481487035951644475889502109932268396602054088191665655558550480133204290146405938653059146135905952719690320904099813065482677370818218405707464560254067823777239447333110895940943577170771551361947455139549294902473185547836190909400042378840354017046143053930340309262799020429805074094393090163162995168668702872679410101180277275896573023202647140666941834104609030066910806359839567394281286867049520368985900995802401068065444742167729067839305782268413373568821982165018002596846563730007232379088891018694180686477811180677385972055134450670312684192492719053776622645722298812201970650873740819555953601146557365281008128029596972912447934606868267751682378091861212226580174746306546210447115870637113195737635676880274409093447839914436155794127927658402307722933929074644730254117385312008111269479538575791259446314282610256409489087925207700562853506361177517905452218953631223601941876278322540215183553169973146401786681065644000727743728477566990286999185179532943702938782236469962955100316485242074905870863192415755978642018669903966843411882858728238157390760813371240638092132220210293434714088040911550297765150900046631104846216560183668324087150635282936442170810609891385900384995663813089933438959123486904784957284552556395926955409799318129118215673731057690724533154579020239203337504492606325850618455282394711257919227715384184522098113996)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10714348990231995737273165455589612829812680258034637010101360113923103715644550091694952000107291,10714348990231995737273165455940108595146871492717375697593809602811571044568540483024976569545648,87771946927980509079741771412190135291391628130250610975208124572619938593764195512589975379614217155,69726994941178792305619355238115452219296141434913162334063768459161997206616203957898397127675065285,87771946927980509079741771412190135291391628130208704607920897599490034145819104520405995530517328840,87771946927980509079741771412190108324862942750284085772285933849629958488743738517299194973512643578,14583710411807144538607480695137386368800878910710167407660491758402447695974734153401608938438260888616696107254493949480319792896390143]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 11184316862820136017640596249437215041410401446229512341670599191804955815412382890069107214873072066806607927642464104310407455207768991828233320286126020944606691082003185567825395074633011121950701403412253834397363333256837289119022731356680195326744756248573893934745901835009124548839776191025942366725445892964094785878017331266464698449010731106459464801581199992656752358826834812301640164604853789047564466830215592426350648257775287883112621817074328376150881121337878755630255283543114010070140966770488937237228458872282930036461382390438324553558596864967224340212265738223416247847830651145913097351947442203560018818756359246561318386531538814240915082996802033274508740479116625917147237874840448702392798579882434378986284228193206539076410723069709669079692401850914870415558146983477922698113628861057194594839184684977085523902597196706376463648541625988298391440860586008237618105086554693211811596736857233318405870596203687031198274259142409759842843120655902002236199021772614716854590643480407952490310720791814117030315780981367015073738819023580718317714375542072890412410128824111545083653188973498698398601318912080358623850787684383666067405874572155441247526148610560370841819057644508215698774727013820238128551602108751906525816451643863550232179810833333283975622510179373327639906027928374871497289047670688250806611676059905322619920386107047263632754898399299101939174339967405718408509573436317399676443106780629559249589040275410519959048058302675786798978302002071074969465252398209567633936967882959854477532762494022443198726573152845770703805609945475356190679974474859033743511568528452447034322889955799997081411790557621677926164847504638200018425245112720900690241006528030199463980116503500757816133308570100748958462446618602466661797542168888133648421703611309348733509597828647808415767209753499376694981739269606467076514416245031165574671372202008563798262088811819790996713973531378598683883117973160449848402489247648431250552297950504445021862014763572706833004418819557343800323040982797261848042812917841253264847105744364513081217299683679800541772020148172655629364964478021894893204801767633376928340565699964905581236023769175211809475696442658478907595057374932447420937839683325656532727445984512028127273443096479005715270070475398470329555621006210980140849124057332223388873058532548033633095001536748811609870457638803420587960750064848973991437750051042292827029115419516585970246223652755057928227952905014528605402420918647351566130667921325784733974779283211684605133432510892622801467899507177347985764846604819284953182412051124523620350190210828969576929121801499988083210719680840669908605639302750327859409579384105851120128691784626801486381741377476)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38332820853852205950486095236298056572614383430128181335365937341946679581739870828544237577747577540536535463103,1307903929471679167147603205028028909889243195560868775647138685781628871538281041060081808635,11419337370171560594005867631127132563045102845,3308842611684341837422156461070385885718638840319653074664634402653454279990067640963450754427326773221999512734083953922,34401264526974473646414918148338948,42145868917983186117252649469145431288962436784506780641043051640834460668578262275585936538738598723627871667819646805980429,571203542558136666567633758110642447188592823018006014842737628460754702819117962242337726795540638840078,4679299420636255572522055139284223646908200176810352843110762302032440021191066885640479395150368963578410257,8511596062155614295119550199965261868863524209201569648751141335446485014188604362437441813067026,397742645509565734193313046,397747367876048603838526748,49455591922306468702013425501135564672069280125239920316087034101667537185055944809391235360599402204812516898123,26694136973138362909997292354876750,405140209027534591606893981705302545793591542785965427229384983360860464619994635428096599122707844458813271138481519,736945747171438764065704129662256282927251098580178179279842020203027325742524348685995333379345235424767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3129263445509781281994007050671811429388232132046792849449167246302500673280781084795177072946665728334802750428636930451824076662193695945462284653391991368697274924616580745878271343068759473438403463068748098971126842480332077860776836612684525716709846982955828374670524929747903274689577898059301532526054035446985686341809030919248172761757372306342672388576337206678395311152965248850515172441695090714125376700467919053548660130770125656554454668500572262586012277034572497023716645802913950972996812853523345860423161981640993797359877090749109172871942213128082502629689937315483793077629473877598249108220370203164934664548612784536929013737942997645503568761445440925269452479144142705024999348024558007076751338189382246200570102817287565181587055193283517217941655459900865602639724227913337294608536091105922148018468137734650878060339974523851315912458320910074567141562440503169169776518413473647332930122343089182021937444355138997814853469318207367699189876686516162855244764238357002963641911241301130438067968818053511709139946706970607302431930572416710333155710499138640393473491919595755979772903533189089050080537630164546206306381000210133849542515497533208448698152547507894964645804441131707175703110813039586007805102744455337592132785278317202919337153299451647548488382563672080377876653476844427316263898395541823622551840712714981039766177835229179328618734763060746332003655529029478100676867707551349710132797078318126999002758358963793092680093756724907182288147275520821404128418500737772604807149948900829254266137580780578350585837119624115211039231640022470794801187778814750788591636516964054130944777478335402291825800590814632705512473146626450959555357695836065528269566325008600253713224565494583311387009269400166151430212067661814882046563604677673190079144100476811990259806390559977864459355366031311023911074530715816349974973969826828663442051866526451829582580854514947737120761502560288676364053075678737627307333256173073238574003117768225014547470046894106675896499546431070104975071218577604935886308589230230787002439644184364523654792389906164802461462664334874385446832936412161899047683171379337494486387049905394461584635542866150984969070230416554819015775277781361408395467652463043949074973216905463107319983844876598006444494988122674564048605130335324870536482700763014021829451752863866605359394865906402864006261368814010595957695517694035045021942841588050823471911300988258112783240990330163553934296026483633159929331958819286823513950568110858004725547942823920725261916221502503226033503011703974725317710445775368633198339284637908056153615649129002394223713484591029925938666165997062983006160020147042601576298015530331421154372989402841327744347741842626506479207369382587492251744025046730507145309213036)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [40242836255903469112285819234072105,3046561925524084734128402772957646294936393251857840021240517857166748152423290552866290742786949930289313347680205911614,18190303615955181025655741427587460889590859285907229101995862919827555457213399965498882712319571,24345959509688570215569535715598959681446047591612351726852505262858040889898889033303,1340496505093030944527898336042578960466066689859523755657316932971298972334494428359016167244,93547479525076170456096761154250040146663539685198,246687807762298498210787834940886099027501190312671274856866341314958314303205849657948106,135618056532608894925427313817348788783907360833261846440084593096146648589356070832363622009139214305,1039013191181105260634710582953005008490388089550460835729549689782903526319980891212135643110,334985658634514376574805911455626180585,94907467507475165509617105647683127328499381447931364937217341223641719372806351761807391456080582643280855305362490843690677755191090067439,246687868500345965244432552577251243472671542011906386336948630587048951963993589344024560,571203542558136665075299946687815855189278239167026341291828879138760158052162653490267838748123135916017,38332820853852205650100675701016360115471975888873622103598052337917602098479266536873043094353987976310827366386,4679299420636255572522055139284223646908200176810352843110762302032505360060166727920322488867077586031851507,4679299420636255572522055139284223646908200176810352843110762302032505360060166727917904637227848327682439156,4714346501600092891179363776501,4679299420636255572522055139284223646908200176810352843095795794113961276351085386521870791405811891882276854,4679299420636255572522055139284223646908200176810352843110762302032505357401467317722268128526020242527336439,38332820853852205650100675701016360115471975888873622103598052337917602098479266374564248663569209373736852109304,571203542558136666567633683994656206897973654395795024791967259958338045977676011650606190650268932225017,38332820853852205650100675701016360115471975848430410490763364778250283947726505015680692915269305561478416414714,79967857157704109998753557414622631331734147625407285310684983695142068867481922492865444243627196696538606843899,9853441257835905350546654199901760153868941167121331502601473621266179013720485600809319835385915971635099644,9706657346412540773803561662602426589657961007814561510682267935545415949650822573092838647986867927695603709,9780049302124223062175107931252093371763451087467946506641870778405797481685654086951079241686391949665351678,9486481479277493908688922856653426243341490768854406522803459406964271353546328031518116866888295861786359807]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1899427201245658136193873193936916178810358677540550580363755358527939899546461125812645395795852257765773545717398477470295949433541647928251914324446362051567407345547646634671742503187387276860927079959836680615773867094418434556937009608855078585513883088336939666156477727691540935876257209205662970549363085149892942034329952068714856998347028584493587551511675587410505335459402239059867133739298800863476741868938255907254981930139696523240377467226083706207166683330281092612122668336594699078282793124542554569973675856827797469428528260715634837640804201796497601316359925990350186252484137348941035527989019118364310720464388072994729094248575847396435708885289865485207806404691132278959303719093210036209974823034799043330008475684314186214449376275945980432107443895610268408076125315787176139627756458522693456688550094135366191311043551201267577215908469503047340670350373428144954409797555850808963688172628990943673465293933065787575437577162379699463535999350366350658801690058251423132090618740869297010221205058690486062982950999384421930338244163291893029736872172666424200080266011587103791503715270176166802262488427989664980492925164731197408596199650654069188133225567540029822692966373432296195833816202193057150016527603150414007807842539949478097399552737157430067515850880257405490109545694501660908007176259840380346385392108525977497372398896006144565034415105172290041943757811320370951673249646218979085637539422374499222497910849751806314990121713943627932698307015960745403353373727886953098568588370737185535648185415966115112821020182052334290578869882497905530489191089648672968431143620336557015737869983845119853839126621874723992066769428855556178064951559342372894743271930316393791944070478142928771656431029546439328407142868726069745280765253441397292663087088652845214063717114695028894244442445062233183636001216276361101341796128979807328656366794707909320148058227644707064448993884712833705819661848378100353853082394981736904389461088911315319327502739869728342814405583007721964388132919017747009841365335837736020451913039105094785679106278001903967087900458585988589413760613887978164168482736944323181683731627451432624351049073957858026135077002467517810392253814759329742956611255333918486794227414862383446822524683680461783781433614743625323058217643843845885829510122024219907256326231428809862862411008043201445558555875980064355724446649730796373451388973579628674147760042773835715365869004864892668457210050008219682585399843960412419737401065568613948142498176580215889994577166832690346002780937674230553558008640379432191263326074333295830911785260868362771899171179802543924794283357847448067614456818100822465713032133655862768930422726006872283378779654809182319311266692744166056871729116630563787071769057082818850880917445950424674451492149328472029061208773753514647354670990276160334053472574700375906117682846119298660895335669)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [9559873434989176197060469125303093025446980848507791518763062249824652885581159545376357460587819883756107776,4679299420636255572522055139284223646908200181747268323193121623280957287412019781491255704864073605449889793,38332820853852205650100675701016360115471975888873622103598067304426055833227809455407099368674270770365741512706,38332820853852205650100675701016360115471975848430410490714327914829080930133552624799239887651807665791931889667,184143670566337494187296301964870803175329984923672832223113797514658665353488238498737966791464811658079699097824238023167031300,571203542558136666567633683994656206897973654395795024793794226322326649765342040403103434623753811769349,4679299420636255572522055139284223646908200176810352843110762302032489026506554522874076246885920861157701638,80118163883001635325338484172817148901486191308537417782410205416700292969968878848280045573854842341535168706567,38332820853852205650100675701016360115471975848430410490763364778250283936838133888208554542377770027191168514056,4679299420636255572522055139284223646908200176810352843110762302032505359395552730025446700775944797542266889,4679299420636255572522055139284223646908200181747268323193121623280957287412019781487626270947962522706229259,4679299420636255572522055139284223646908200181747268323193121623280957287412019751777067394260292761641138188,4679299420636255572522055139284223646908200181747268323193121623280957287412019840922049440075288783658006542,9780049302124223062175107931252093371763451087467946506641870778405797481685654086951079241812501536666925071,79516936981811534018998777140039078622478016576016887895509138927988047459539539086753338630268341553558993352720,69726994941178792305619346190753931506100299608861697362300690912883062253120979548585434889706387473,571203542558136666567633683994656206897973654395795024791967259958338045977676011650606100573878338304018,38332820853852205650100675701016360115471975848430410490763364778250239308124482859289301938001001715834290288659,38332820853852205650100675701016360115471975888873622103598052337917602098479266374465204995289184382145479686164,641552246205901466880568222306164228624069976973113983973023792747019942858314521745220531134735129172746120206596117,38332820853852205650100675701016360115471975848430410490640759141727638260227745727216497956964794907683041949718,9761701313196302490082221364089676676237078567555002041211879262134526249135287351094884909460794998291281944,2572472061417531545072637831927611572764233123023601031080583978393195944893606275720597354138936606148165295451060418585,1508504949279436752383684121359708517576193632074241385074268366558883496530874563395587024259154321249944362323147914877306243495962,2572472061417531545072637831927611572764233123023601031085521094887668375385326084934495216923800439997788215116795328539,314022468434757268685624735342726022065946426371224770724026224153264902594200835261805496932483966885272503034427420,2562130941038199267744642204284782865426811075992145093034836497970086390195131636985250829101785644972204819335544194468871491663901,38332820853852205650100675701016360115471975848430410490763364778250283909614879920535585009437546997161186670622,4679299420636255572522055139284223646908200176810352843110762302032499915542295992902489223234129419391055903,1191613929833533018808864912608603109892221504828442414264156636224470191395214460439796267971762282674208,9633265390700858485432015393952759807552470928161176514722665092685034417615991059234598054413453492727429153,586143174992221730488601207584872492661671955017040574527188724963406509872373034843166917523736431121325145899251746,9486481479277493908688922856653426243341490768854406522803460503224429062778978682971335385765665416851601443,571203542558136666567633683994656206897973654395795024793794226322326649765342040403103434623753006463012,334955385490206925510021941526921733703293257210448850352102085749514280989860344217645537150176694748573644001228839,4679299420636255572522055139284223646908200176810352843110762302032440021191797082101608239282979126747707433,2572472061417531545072637831927611572764233123023601031105268354852624815966219817093679184887634792631276452722595969070,285799435537612702230394084892914169903,2867124607391488902298267562705913420156451265923518011558499000153033090936125180182138378336657903202587561648782500311639787681842,434691713674830451016103261780410256147401347238814512230346203429011264223978994790099563367339197594475751490566195,1882348074798004243476188353199258274817325257377470859982548871171194875848551836705912961078,13384336861194500430983146754726475297449886679808337240100969821338951182216281482737011834402875,2971918885460030543892765590283076132989019481397992104631944094227936629159802944,573444380992459056695010843180760292470971464827521776103179639042840619358022527816374787446206445500481,38332820853852205650100675701016360115471975848430410490763364778250283936838133888208554542377770007399959214146,38332820853852205650100675701016360115471975848430410490763364778249748653609183871673747134771425994941078288453,38332820853852205650100675701016360115471975848430410490763364778250283947727169629678585373205757445217078851794,24345959509688570215556369469600570192780614453795158583522692133930975243947593185699,109644454175810628323466793684360308258647832227090612484406843407265218348668897726423754613335374304,69726994941178792305619355238225988000632463443412761515377235652110576766484314138735730883878304226,109644454175810628323466793683366321963585096043325355757148917270713333906178683106381407383525112291,7358114763638707545914081066057660550357685601560053293779020198092449360966050171036528475293367261248731633,2750759804492452278672352797862777338628865302596429419070675964975164428907949303378379143616764667123537247004845446131815224031733,7358114763638707545914081066057651502996232317854581960504142077856090540241166279677844681480246766512224758,205446827511500021283088558137623153855372630252633327368361549352548637401572939963641972953865398859168863233618444797734419153398150576639]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 72243401829369546718463854725851155074949514256520473129088088098766445846146349823981416968661225235653014421204547109491446479009118798044161072554827346958481982624592722151481670747578760079724571218338683727240595509072336145015854512242999180727559562400186280679489481227309222507899462905488794638542521580499282847528278226293467957949980231260022316063732864987938167906030185689236883847514108935502934309378519503917430574370361738920609991433894600263205698160646531438332749873203359272819714988553667857855984921340431647559327064779372094591486457003578657356871887346689226950862895273561467261438524871287135200154892236622262333266896160129020165951150923621244673179497283106659448668738934364655929861588485464189126664524516613206746469265321856730666273573950065752445123169992209361513120309224935800111908670166918530425959830221766451423133752050821363314933680300895509532842176664700624363930944484909288299521311241419938125866876366903509465174076372270489395836863652141795744542877586578059906142742337329090618735337879581310015874422622286201981748283913983399621710062913447662563788757019505715082613763357103116441540375072238348694421962500608432523523918407176995244766693459192504942734817426097733912595141243853518254691010035056803882913251407159824635485997801088069339511523757835697341703962356101294244127692783660393290758115243612977352627632873465260097355704310084771677528711477520774037831032200790651552570245828699944358513697133672296379367767734994876209027472297023224737449555274613904646390228003030223417396525117004108348648319482949069693450549443120101953828052103310675999508401440081430970802896108761766988580448925792525459143186684172608832114625372877564318476715361614236656824981194330621693397471419865661562044285538230875039305587106227244733818457759951077215944280875656433161586785949444862858982367529882851283868709377176430780939508039317410603715029529329035698784253520524172452562459353125631215226251465455264796522947247730640022713209786697107290518114339100365298846038153999771187210243363265517135695974430091236401361015140122431825925330471222600606479960369492772645010843352922430814649191350316056146361670301347361913386476275714663898903895560376872812124863881759672188641786002404684179497036177907389371179716252092528504885933946473278655128371819568461411325839828761703316164180018982759313350655825348701648503926340047290188694400346949242266706580900187389789140628376554041118144612663460440291257243799607564860149374623815952136670170825552048345008645874271402482364787644361004955455181792123477186040492408029902620656363097021066424008557435630690072824010927645493579189029316071045611177198223852707898332133578472332729701600309091970180697218825864803179179696885866613108179617563805441310142169408433442940547038160878784762710754750305184908813451164415962745171945591278549188773028459275791413159918990731283419969380570054369822546351148242623467476870232608905192582998943189374357746)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [38332820853852205650100675701016360115471975848430410490763364778250283947727169629678585375271954933049366526507,69726994941178792305619355238115533099137147272174010754565716225240685385785165413280649392687266501,4801684889536280416162621092535276952097003972311244687699055030277403894162656704859854593022711809570957064199336999622,586143174992221730488601207584872128322309149165826198240953018329336345928265112378687301457586210300841754200488648,1633829685685196940950554515173529415657478138547418575748921157678329879500414914049425390284,74648475970377156740646483745384412608463008498634911982738278211266624496190617021768046750513674967,76662888965044087157826014789216844817860759143993789016873124023743419406400939342441000195632922353057893825248,41038415305645050413257527042242580765954833694702975133840898616912788526823630521279850508017961758500984044380,9112358713291313175476899176097264935857637982592549999437371351555809094852735490658926122351454,28559851261621995014984613944146784,40891863459698679828946869039151970,611520041609481728274487361968515917295777834195031345218056257020281771798717313152464005640375645617017,74648442579282437533506758052134785536226856641783554908540999813294236514799775727834328224067861407,2754041431522052120456443179347888236867995315562032485727946056417109385441959868329460334633706083594406505839761406975]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 933611739224456121939907984301806639109419309547223888933909931487933434174856857917110127400799288322216585707437411307389109855304772324133530260857605981755702118519852097871113018116348544560051351596653469990079115741624361738514753112272007552973620733122565131799066949160440192379669609897933270188555705518439866452563942005384588864449800683201901525646584220123502462520145009002135848934443858521999487522431542089142292732356495945375833731413305166279344967812832243245083980985281670351759875637872169739230288525350955298317040095806489600150085091159568480118712563351752400830866200598815122623425504447289908032265318878106938557388394313659689187295217402376633067055189945614624606897848261382097813099815204268100054502321001638446027679643152486103917864137897203623604681115484252142484147418995649708660191844434851411226184602723527818474631083397886696854900489876192887363753111745199655757900378526414925800609452914209448748683574255382749537704426247266828328717172465179781993794663730153188882399055881487832370235249556504750938165077700997110326339553354236875474181098981820570806187140783170267678429123012123739844406063888490433057131795501374923244337438901252307699708620618240471014317322809175775149930001920127476665984272638212440535142807501569965890379015128024222336983314376216913710204342514419454329931091229203632150530136225302072506761675698007666222003157112152739185732577263063779508216155749151354444227268884970472069084048270981423588392527971422855160307565758220103034781793115442068954965056260922243097639347333672064273620094658918387359301831401641036010288065204034694271206612693878476059414654522910444647161315041691983411315414935921585440824375923584002422855602668479964458202054924261052717217783925781051614638066982883925906456919844053286298930192327381633113529439349322708951004891091882084589978581978722950758317213105636462564188476652996310192563785524241869552719908825358116823612177450858237283051136209284860733647352083662391141667620838199073788932530635142972573558111121446777771548893838830932410413762475186252599839936928530322877616126116691460326816118428952461995645028505247677415546726740524477278441967014941179229384573883992689315989284855430926666388258110317535063866475407571718544881874472147666201751070699763037320282653865017014298987637932356020617391424811153092264022776956149396848406277907407044953927566360023209900753484913372520131839184943706556156172017122305127354496635163291649831406751740377209031955664935411717399600584460767448072744081375551119092884736859699708393493502300827551856765087044462374223716709062595592151355988592026954927813302231139261346129199359694590998536255301232521194856250235475458049135786466414420625967562194664501716801279109771274889399997902026418870739148)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8511596062155614295119550199965261869867909550665989105437848522113752749882438027246395994520598,4679299420636255572522055139284223646908200176810352843095795793578705272649608784114497325293684220774956056,571203542558136666567633869271047231305495686741780225205385991791417546201039442772699516594972782607611,233962301555014425119827921705714105597,349989392016435062692352814444132401647480151785751704517246487273101590013651749245465894097347680841665714784063417337772096767,334986145461866096401557599533188005129,69726994941178792305619366998249488394656087684910462690471627287533104144529012568457110307431628185,38332820853852205650100675701016360115473411492553674541591798459137656772603280011204779409370611485580732775834,38332820853852205650100688134704510031621669612013940342825814174128117187674173885463592928701287364972305825179,38332820853852205650100688134704510031622221778699731207042572795090804870163588798401591494990589976028614081948,38332820853852205650100675701016360115473411492553674541591798459137656772603280011204773363413275781533733600669,4679299420636255572522055139284223646908375426337118474315405085343952242749423799766493207459417863376453022,38332820853852205650100675701016360115473411492553674541591798459137656788938829493664286151991243727927920147871,38332820853852205650100675701016360115473411492553674541591798459137656788938829493664286151253211822198813212064,38332820853852205650100688134704510031621669612018876856375160189322306726945270427903340594311392759697209671073,69726994941178792305619346190753998909262395949468470600576163479666525246433450550818208074097081762,4679299420636255621412413030362112033789921543867738684896893608001577832372257031896745635578861287158955427,38332820853852205650100688134704510031621669612018876856375160189322306726945270427903340594311392759695599058340,4679299420636255572522055139284223646908375426337118474315405085343946798231553084573836523974339957331443109,38332820853852205650100675701016360115473411492553674541591813425645932106831431270509774897079573322590886935974,4679299420636255572522055139284223646908375426337118474315405085343952242749423799777374277867850856203926951,3046561925524084734128402772957646294936393251859275665363781907848080220320014441292586334533809942493916358183301004713,371894766299326749771533541620806432487352691877352986494602283672857335800713033211845869980116459011367624482340266,4679299420636255572522055139284223646908375426337118474315405085343946798231553084573834457686769134695726507,4679299420636255572522055139284223646908375426337118474315405085343946798231553084573835195718690259649805740,3046561925524084734128402772957646294936393251859275665363781907848047294879574988883498133762214627129257177498440023469,4679299420636255572522055139284223646908375426337118474315405085343946798231553084573835195718674864876404142,38332820853852205650100687637381273621835579623317483662872554117032823788289664664901223097849283887613851319727,38332820853852205650100675701016360115473080208729028594530001590856267475381562357974115230815963695413106687408,4679299420636255572522055139284223646908375426337118474315405085343946798231553084573835195718674863802662321,38332820853852205650100675701016360115473411492553674541591813425645932101386913399764855961351296561483402558898,314022468434757268685624735342726022065946426150341922739329098895020219594472544030916874789760661406928197327633843,172635677713468773026805185870982906771863069797168181527474704529505084614224461840947338502390764963543560144371802344301641140,312758719854168261599582778904379385052232760008108131337386751784890173476498031758226674343825816035287753418882643491045883317,4679299420636255572522056657068421634719442091310295451990136300194804909594433395555223679910752706369797558,19262901058964509285201038696777627253966542805034821884723369699294893659191341448028169932249198037268158193082960444080500759876189623,38332820853852205650100680674855941641885395350554199930466152895862673563873568484149866719440518629798789103032,2572472061417531545072637831927611572764329467469821557511947350695046969910583992052670944554489210595036832759772462521,38332820853852205650100688134704510031622221778699730805185462087073964876004397950938916129750342400555717082554,38332820853852205650100675701016360115473411492553674541591813425645932134054020624273983654911801717306083622331,1414231471828736177553322167370423852084981680403453370428107863898481700989426466125081252507754621165240031197959534778262204038591,70273941129716413684761753597789114863971868759398173941893026193235112792656969234924581243939044801,69726994941178792305619366998249488417693553761374802076007219083904834695812011905735450326057729494,4679299420636255572522056535651619489114163824975434923064764942547718172845162125831035579747582723492003309,31538430745548006926624557476788948705479056400198472610991663003028362470222464332793960546447750788277763288023012154936094644832912930347156551037954729401147282679559994879]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3798355936076905001538213596743540566360006152602814188527247657638734352819516222848917290868378732951340577736393281265008788554422418759484014402424956860479116251975711747696459233877916076164931464779481467577162501887413656803626417602591837909472747969514298378399573196344776533199384215373607856040754239717356774496870414767084455851698163403581212177622359869974613578606520410024337904764455624960342298206200047637232369854649188336996209834714994050462433258664506856391019595956448893700636601106224319039859241509966616477571057494030989689175916310189255885618744366577658356986153435662029640247937073276720703207901984956174714558243525930750325851781360863543508949403362984615164863322082882745365235695217589553657429948199809510663461341873319616453379989251626019675750511717008449917105227218327696651242909914765277129045617534878007405268644947920924402369632034008343175490127867158719652320831819477392965750845903891024750791325183527878582554527529081930726409846879724604425500909426166398616890034378674117774988906064563467951001225060709970153196297564980713179257237350258612180739347973108529041307409829846367366194117414754486658006673635933050733251807670796178810034931366900744900211467322674021671389252289309678522338409065187475220392863958007998953843205403284347545342987201666144938330189611388385767259503839679731405579506282382753485415703572928335248049967912353823447605870343137191698237234120355399436313943042844764324281883007778529953838428711186737577818266629371665833877023581034041797434056222872480348289258637843201939243376714514805110699505092364471339878383445350912515961204499707765204613393941330783193535485502730513510650472898702480995251406035862097370985792240165829376266999966196388637959324805003405534480509134032783388667918773891360423928514475383388386501902442965580244150178818160813764588155262852375754810480032055932323582964794386335291807154809205417874111176021572723952657449790758959034364002272868306809162933156721080928500555503187357832186370416869661487770673396510954823518594796068599668078932512754085582220890479876366249562553024479453484923832157662859105101469284831986862299533949083317005315334698023085938405407642863022505011356623461713053971578147995678883906882612592904918342036947035811495188688279992527040292420931221133315016094707926086345169853382639382783991273492368596826687310033959766629907894155199407939607968899959668925152509137335427050190904511966806635649074047038616195245243328555490360081813805311161030517677282504956020934715261321828136682075256795136200179821085713233507686193115685593815832482439185924268233239537154900779428693097523188150132428756884419553888411942200224577129193099487293497777354062545350806418790151091755166462425854761141933725067467709608943341162400987350637780310023460528705899260613298873819038221352334066725812446367861697191426406422484578031279361482918525376127947505832)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [8511596062155614295119551635528502001300791953724421715145462315372693377017701369220432073440848,3683345481734101248573577778785181613232545741056749332877993626240694940939501140,314022468434757268685624735342726022065958186946999701844720012977255684281166069187175555029106112928045826251538005,38332820853852205650100675701016360115473411492553674541591798459137656772603279930075140994763929800786575474262,247185130998708284852754464644035327741666331152269228630792837823416679776761890575236702,8511596062155614384050592034581787560615919166567564405080451859769631495112128561229877555084896,69726994941178792305619346190753998909262395826850867668300795203091016171232909744614483924755791458,4679299420636255572522055139284223646908200181747268323193121623280957287412019751777067394170200977615994481,229778817724365752377356553859706853703933920286395848844634287524704420498297405176200848,314022468434757271146382092176249181167759030339637394221524421103366189286826268730266335641180536452955202180464275,135891462873206771415936820409882192584434514418408117815312523091423872082616134989736291754313891479,22313211418732307746172214283937950205781422379511960972414408786857505132791870118803611301769170114756164533087439362834126,3683345481734101248573577778785182709492670779856508990647640959549060123029061328,8511596062155614295119550200019198220859058364236603883059401757020466095184755372904275058474706,314022468434757268685624735342726022065958186946999701844720012977255684414986891211935444128473012294584503806050085,8477342088241862443584140431040877700600476489529180218159264580283910097469928636189450187648203517851713320,135891462873206771415936820408777778339595204153479400185061793934655335084485844010141961746127109974,69726994941178792305619346190753931506101304092264918562117612619453406097900201087350542131139821400,9119741196797508036229742780036435630619038415340163954166846422211598352874694933225344751083354064039296881,135891462873206771415981287289449679691083615555164055116955871027448473483726535149078129766798835632,16588313339014498463859475147555881144970117694515432127455724535434257482770841069933698639577020,9119521700719082466831191513405092333918346782225756701995365175320276067430910368978373812736708879839248375,612000741558605607471358942231057004070877527434986065760306965065182098966716278716310970326129739166723669995143167]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 61552462116029024877496179401842174402586421543261150931063066112843709159008388076001928351714329246840619977073155766785074202431052106099923569182835497548773087605180300346723364842538458614868251469234086602259597830258821627425483218616071485348881837706368058003776995356698967358591817117113815966458419404346927116903953155395881861013170064767159498822136107481993865519408637231892033294602112349955721013762028059341762451271647467721011432352717019117541813314081490708380859158253175671092905243608822772158048128731463905991494394489173815722326722957360235404048222902545957383248384293945141683502713327294990104482424835459494817821369576272279957525488049903398110625085237726675488171940615955257685271390854753211469690163272528956224001556221987636022650325358119441843211129409123334027594894388000662661048016209996776527711742414619738905890928285410725602880160440739230972266687528187303818055714273447949012310593679283786955898647282119595049983071300339379303746063518895324429331060139927020787570096575411818152153305857481893636507859491644386487866810581186600975149684522990983770103125308029846436447182126375565441283935947319060989943487920977401231953260201732882606914339456286994667257925678554027475614998320434223040338838309918203518988311663943112617309655409792006505821822305524914164949148181849836130833614419881734922401648261431737086660380255148974252564610341223767202502292432404262478376425779254218321757955072649029109218909721743438854853123595449844387474279600580973387680629968297946843648772470047479186582182395751631268006652147902505289913900316796776293897997851711511327129649878885181966068015589273653086117156338578799918314621370123119422739917661941655659049158919444357470553519978771155801097819759622733868247058363208165918305251376848492619103133357579351013624177742222035073076942990308506893392977523455201902956872116728607723220055558202569800574407377315704316246649062429971562876786865417776019560525065866340467651067188552375719769734420129182550107068336984815959959594036039670390304530029033315552754162384022539935339866074537983565760639687119023650845111589167591345422027319507309561986355454442277951658781760680523408419297296979141270794310439393561032144497723283765360878661111497428041302724619030567587571377717368082160885448387263370735922234860262379710884218528047875299368445020514704455001754365852959889468888274671842315059876192999620116359783180697790953628334086646548325428173933133526633949307025017235938500687286046734044354720085301424795235073273500948612813546570365598163437159494014527178772999781071276463415306942945878996301277542017296728678301205802282315084907148306212155248468474278277701081657357409120550428218167605147076475813215278102615407007963695438553300789388478986958132458577759776610955470146617618850882864025861422423568879953549750169682385091729)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [38332820853852205650100675701016360115471975848430410490763364778250283936838133888208554544443967495232246890680,76661127558107006782925469530502306925215376773186987021054637727685626258601911824752211681383843577152019742905,69446386386877337137808684343191978076065630594918844832310863653856794343728892518285802259135529533585097867464,8511596062155614332175736056587667829523158477563453359220928587777469179267994127984713114173645,4679299420636255572522055139284223646908375426337118474315405085343952242749423997852615528775247628460999008,571203542558136666567633683994656206897973654395795024791967259958338045977676008021172274539186188566881,1039013191181105260634710582953007820681071251701264734117220145336226337229949371680515277174,4679299420636255572522055139284223646908375426337118474315405085343946798231553262839620622950095964331950457,571203542558136666567633684001895310875834305346521027722717856768170134897509946938029961417129040396667,233962301564951795799764016896077218173,4679299420636255572522055139284223646908375426337118474315405085343946798231553262839620622914047373419331968,312758719854168261599582792343668123951569541007767418512702090127501005254174537408644275353449615574786759335813484944143008129,573444380992459056695678694928773936219502353020769135319582754162612916733743110659143715885049094193538,70000534789118537194215190816859461697897126504243259929248738395539070475269266136398930816301908355,70000534789118537194296711166087277242354929164750715871214357551089569067625227692804167150285734278,70000534789118537194215190819509840139791500932804388253542814191061764041073384746301710115266478471,70000534789118537194215190819509840138145996375483182211387845008504413536090648880668130251917869448,571203542558136672038918111453558974932048002368699732213081743138761559724481641141396441167820214092169,69726994941178792852046886794381428181280379695098021861517907139135516548387407928428510413481689482,573444380992459056695496532663943573902345889338435453507679876344206558025148249847854311271884296143243,8511596062155614332175736056264132010856117924581748974042471859467116654046437392706843766276492,8511596062155614295119551746091259741946798669005918078374161998089787294618965446753012020265357,571203542558136671044028805022455818068293698096838806601390039233893461786738907175221211521425751523726,571203542558136671043725240761491949172770167506610522363376016909497110148759711571999536611978536665487,8511596062155614332175736056587667829523158477563453359220928587777469179267994127984713114173840,69726994941178792973434047067890375661792951109278514686595706229737865400850517577812670703282012561,69726994941178792852054297488092616416141983680817371845465547235596767039503197348171436990430036370,573444380992459056695132282246651249701548490230906043712684425061884281864913535021028266718408319549843,64636589534304980656110951552469891778075319691528770116341128173198285341458134040304651815983472268452210786713,70000534789118537194215190816859475177870460079521250895469054932224502835992866100218149319817150874,2572472061417531545072637831927611572764233124833073321771222828263546082051693242464710630870908657757296126970157973915,5376638963954068656825736088319738542497586222163416266650053458435497499961532559575440977590706222845211006276198318495,8511596062155614295119551966812326647247853750592703104442684033025924041196256017021594815807904,8511596062155614295119550199965261868863524167295202361524168205542027165577297895415393523188129,4679299420636255621412413030362090321668734883713345019615493199315596490903000160677271914775156509005431202,36672904358092898409111822608220579,4679299420636255609190197172407060421274896228872760466864283786158530199450294661956214160554057784728076708,69726994941178792305619346190754120237250323065303428676009555944784785814031759806607759289234866598,38619926541107960964539155363053991,44136563633107189239203163097121192,69726994941178792305619346191527169739756275450202225660473887681364919017577710766724249218843787706,573444380992459056695557241066824854940216341850547868777450757181133004087810572902354043382501308744123,69726994941178792305619346191527169739756275450202225660473887681364919017563202623655032758898639329,2795024364603355056516935356242849496687669049260710299778012714611118272667124369651826497912940014021429382741592094415778012578303]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2713244489136939875971801074726775372147785263950465626833426347068448897466551439806541151030026906845475038804093148282998240821894239029002342011755874633434555995429572997643434851579916145607702537665040310618909359803217905100397324076027004283344930536167866781963433893910334713381994636992172780210902179541097183045957947075008093963121304136481790194784562715110596096733886674107249876908918059389040768991672274985679360848469492661699800238082272162989805794712987431037091489218342505458935742494628434131294583837620907134623049607417084309776103819472398106864865189843260761774539914753751654605233077002189148436705000380504282372199263678071272970874217620664543740725044912690492099436398936162227253810000493468071073496394877737722526523193309864463116050187957459301890973106768946090315751722309969922556672890927860641083318239546024877609871737430502609797259043010980369575689280317996000663173433608848169854891998468184361521989837612974098822684929952255406058329012898583712541432828264052806018591316743392886755318505760662741293924337531600115956997599385704535794127610209898568368423175953883091475877417799383753079344057980872421267908754085732854858422616160255960155997506538537107510838166098830633716368828176355462210923939166460345904180635107527399243515136824067434051367508282485716869004992789015745568649377833167580809179063257214084362034894443415938690381238445591566862907564620842202972977847377559145039819275137677855624186736737616183371058055992130310822681459800556265562779825124646106131512744054076276029459963192712457191101072390613406658362594073189575917554204993994676274175892862900740088290493893581911816062776218277547763036607967740857231291220243432502520974831033753726372320658585815824357139192319545075957877142364759059478173937050265713713169325468299493700288913998205415319543833699797585889160593099234658114586216353376982603721460332393409783474672889875394961114383214943067300168356479606761295163681240061651877719076649042244992930949131745490177699246521067567316386821974577192391130727356257084178868414176554575317039732871128132693513234024036892849130173181231415224566806054714425050197931910197940786593733421850188699133715507036791441476273865674498998462170385971767089507756049513632822023206506600170185356057908440559491465369805780419373617081813261961814680067014336509509419260016293014801261110603550013273480795934030750251606959888742780191422529823171960157592848501236039614515895191014839551803926289607788321885193104868118888233977137896461543765518927843767687138640094355453259999678112362770048073814095055428143560715701431171840058144837405413635923050257437782667587458843644483770293909536295757567996970967575260621793429588211656091283088678920345928786330251555092328242036451839851317241433971754641811549558075939130486802441962944370518996367125649227608594217090121222875105964924459719030399897021227351140883165788376436)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [8511596062155614295119549095645406462372592218042263874569566367354116091011133132757193185149489,69726994941178792305619346190754120229022398004729943669868686791429047538406990283986858017883800120,434691713674830451016103261794833237220708277448464573416563974763481503390447269112527435836160214698974652854813246,314022468434757268685624735342726022065946426371224770724026224153264902594200835261805487018083172705798043751006783,148890899172158333981001919717132223065,4679299420636255572522056899902030448506344748899248554356525030174824056909900163517578842861540078702936934,8511596062155614295119549095551017029553602526558192129660351236182530506080605777582452564411250,2572472061417531545072637831927611572764329467469821557511947350695046975391750388060552104890295723282611491438768276340,5110361562714163435500095685493,172635677713468771673989522384084942881467490283624679007337453132954212577350453846540894141948345410471443363815664535784768381,434691713674830451016103261780410256243742175729682643352917572848127991785798379211725337057815673514173805971489692,4660468099328402602663352255618421998455676975186258523019108823635527497451802374401071639006235477640311222342097421234,69726994941178792305619373330629368560385524911448705353091588013235228257749086069243302236225913794,314022468434757268685624735342726811290025182703085734685327465947805521697155015474687177308286287730381322063037386,52912646604149551213466740939609468776366284837232967366684470788583474408831738860320829607122911615950413480921,788459876241528260908525302133423015267379600551508084990149255127267973883674387351994943624393858860025,29171667094931136960318494129044979220084698259692790995478261072761849310487887062362572628449379509554212908171586458207231]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 340950181220279524176192601000164125065755092953471231260830779031949549470133047292919429794601571057882681042002845090904783032356230348896472825658702360909936382326540213547532015803590706190779809521297505328883855130868453927196340690752992800729017170144531877776555481222232868462635880148067541397906312633212227308224779365587573147512038138553609324063290683233070365404493047616050811878157719188762396173289012249331873093746306330500504967449086390067401017109133286367206094439544114861062655257611004658309827935385504040371928323678180524037891060842338476125793447994401220235699263283997510968328726288179905011474071548551609320408425282522403455240861365916706076687913460851209195979635922658041943843973147653520684418332948411538974073533935426363099250622918345449030943206484841353628685257314136948375005267759578843662483594304455745494802083940452355136263003106365636387526309215698094358649443909181720322555904106170758861203039341977417947877077704615455606505619994600088064236942947015851862275748196768702173238418164162065493875366400003567765381334957713118964054804133555899569194025173991910809506518501442353243453409788951648348107309447694892579954776475062210473223194143706606900333172652852423873599406829855713491351900265784220614882844494370001353250237614141540651585623190696052043108049921450125318018772094568608895386630960479188567801937611352332413846165712075872294270070722946651165181270782583168115594277230700627867742097516600323392586442143647010384195603732025685609752752269403065943296293987804094156590214881078446140430862401452696984613155776135088336617663994989927137713832801525862997813905071156388822462745082167264426726977888640089743913254144410446413250810027745289059740952950919725104801378683864193091449367612553903535772155478922445344695518092538241877520547548577968835951728597767560670271821728203594596296668706462695698257585496966451884708105893793466348182656720803200824344261953149134429218695422016493163330960206380166808896989008112400381073430126422268707907645013103130757510600841350294364422228861646715495592048391363579527899546179279505663814836714825021418603793487550433219132185543569382090339527030963376102579003452263886801251705726742399924668911745390265726705076124098496397979637356002857036157663850602703501880854933206745100183013720732555933068186264391711861766143771047203200661259120753467742046886078614370875932878010434758273674361831716290765861653592508146498648511411900993062045409341636106025736133907862068775015315352022949247850569315456753837243246847156263844511285895094278260071391493123561989043930706100623997255347368939003957768936784384969776579485170670569320305927795866740528017000312282678414729891609828973282782223547838496915605563289772658978881785791252532)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1039013191181105260634710582953005008490388089550460835729549689782903524106371602366989452638,28559851264039846780327855999468896,69726994941178792305619354333489728063197213231833977365231705836128369051094047312625685817695782243,4679299420636255572522055139284223646908375426337118474315405085343952242749423819589250609712393771825612133,69726994941178792305619355238115438739322807859551358633268997976216755910384709990623486320406807910,379282642461150714623835861639583724326222435314590805617184486927223485011704911104335198701220335886997499420984679,40891804032533493234227030160852328,2723780690763221160421412876457269312229177536561518673390430760114441544530257582861768957735494398773945846063385658730,7890206442548404136607791513597289718124764036729521800723360296319566947624847036488846260566855969044284779,9358262813115733295633058445949321877180268450193349070709866861901260201179812893936392580956164045054002540,38332820853852205650100675701016360115471975875393648770022732440584094554956156648169615114512106043187163940205,172635677713468771673989522384084942881467490283624679007337385729795129515310847915659332574202098933924956332443801363140429166,69726994941178792305619346190753931506100299608861697362300690912883062253141531877814678550950823279,38332820853852205650100675701016360115473411492553674541591813425645932106831431270420643214250935851011440493936,11419370059209180655724050596507672748895159669,571203542558136666567633683994656206897973654395795024791967259958338045977646297462295586869425123476854,571203542558136666567633683994656206897973654395795024791967259958338045977646297460229425412588609586551,69726994941178792305619382380420169184622881096046641047551129706362411100603717477835763751051183480,69726994941178792791308838421286563491958671930508883041277758523254236679512588108362524784096036217,69726994941178793034142449947294030686131761268910445827589617181464627416316925465783628268690326907,36835133924359249272897684514325885,10794834846150292915297037357214100858006390143,8511596062155614272860329191071332918292869695891513783704241658186138627165422359138470530041216,1252389993793096581571364082364810000647554,1406950368939949107073995426723320669208317021259285891,8511596062155614332175736056264132010856117882675381686815498729562658805435130925684795476395396,69726994941178792973434047065240010699871910255995377328521946970900604195769998931729109907832685957,573444380992459056695253699052415357768476016470750844734577168912408651907362011685320050768602770556294,69726994941178792123449700523415021385409941304568644811760570874090769847339362740501310136925996423,69726994941178792305619372426003671393852748164800384972717307909564122124260936606552411626314777993,233962301564951795799764034490412320138,52912646604149551213466740939609468776366284837232967165768166413589915212227869096552318677828879235664719234447,571203542558136666567633683994657642488209938417148547067660578226648181226442165315933833528868092364179,571203542558136666567633683994656206897995047160292782509204722332024755643500129974496800960166450283926,571203542558136666567633683994656206897973654395795024791967259958338045977646297462295496777641098331543,1414231471828736177553322167370423852084928714484007816287873029536465123247838024301817705813574519038571473784962598666042448397724,127612784337651527384057209231939650976,571203542558136666567633683994657642488209935805727099587470485762980847688350460973804365830143506236833,69726994941178792305619346190864602090464381326608489097695293237929612556249352771984931355300578723,184783056765838292427995120096952665508,248586000563517894830943887106755478949,291121297052627109116717113934910178726,207379932694181875549736223905671824807,291121297082375147793082034157992658344,19536819522772185064599865860910315500262507945,2384868324317068057382035075053933979092394,314022468434757268685624772014347921216887013772901344514225486088344566767704632382314558016008411342544092568602072,314022468434757268685624772014347921216887013772901344514225486088344567124538335624859628765346829170766201296635377,777481973821231007129796822616638402737776690040782877104175846341558389954877396265302022776016039068970102014255286961546649112522037880014335]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3621006991562329436704688503748450282972995891378163453911513442517880940549091729768033738760099752993683323240077018389941294153584954131719446596767236589437383406248719743561504755068914473116731769211639229258092090593964687113802018526381543663668090693433698293318577839820799172099825318668094466188988027608104682936112131636739296786482043011035378752369305501351179468314775617747045284117641079101418745397627209163104903433181086365299725778434653023300741030686954678190917580807473093860283513836345929794666957556253845885774465042905078080095725295775013003101842774012055671466896754118121356982797908094819621328887376721984803689287679755274765988652719805177666167932284796966591842477013166699684277479798400956884242490422503945877861443124772853384891972694872089949763611952403752571449085113303675284837996365887555731651903182174895227070642909094883436668829603299672208283508629617357417506068845004085301060523262274503064156005783123264951548368609239062565104984153460936362682262012515902854429084448669924225788785354842751340457118902875566828905806139627634413055343622370511240488586408973277970937971169061465742898249967363922366650036966697740791485595469217140597794680333327506839513072657425921436711614899726812455332379626270037251770017781659562322992166466088406412080820195311092490699193295454762611821791631294140226092662110211287421597525460303274786010819930632552350368953478197900235761208878781781636454708005544796324116083061196130428187790415528679066450306336950846418436936250479565481115161185460137933219663515413707125123197744692604463937965413783562433053369341339807681580532196818024820518373238106673097376577194959687906174173932179963073790907180760485950043898639943199382483775450813451597946251817638212096766642220695724787670708620280356414886215624338999922334740164315675778818505437133845537718523794228522635191890811652798281952087190064367673254106214184352215382718208925282071879190262561777928050827086895855265878125902921183875061045157129032777703442832332873131053097510507662480282763023905332255847259725070341091087420838538469427731257685656444320654235107376217703851256158640881065321744925741746470372797318641194397394977879146203235322698969044341150184335842991227585524561968903798093818453729172258020630444713445212011509782107870709685418444021079325319208899347504287642270479697453373385135027947389817123321948017360772511468435697686970144868992517021933918057717975464794257684290053867797493981180285774090558403360691801662318217960187624221144825142631516521023235375978262903826687015568242234259257457040321941869812531335790481962777537216956862260323039823076111198021774107282537798400780403718515072991157546333888312122954377410937521395912944593451027792515203089049587208580706171618410267000828316545138352754841722507778541612661330445748134292788157503249602120565691832275363120514996585238374669334638764427412162588677915712942051301)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1039013191181105260634710582953005008490429995917748062702679594260562805917916557084394112676,1039013191181105260634710582956299633264735793280712443463381016927493070062713422803630147469,314022468434757268685624735342726022065946426150341922739329098924950676866824511285776411327066167618731844212737952,53062953329447076540051667697803993773095523234821446792192978062240473007087218345947838960287683315988852492201,1039013191181105260634710582953005008490388089550460835729549689782903523220927886828930975665,571203542558136666567633683994656206897973654395795024791967259958338045004011395024250946950205425174504,69726994941178792305619346190753931506100299608861697362300690912883062055044527600808834236390950911]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1037279496857188028065049374928116913569391621312669548946506231930454172671862951707796763176674970798736898086728520330083105843550395451465395800483498025760111373841500140590152818011589275729857324167515148291141729332742013006371139327338044100933165726379861893322477799222401935761481189900439334128335837110292055142034066618682331542739990817882272653954381307356816412908523523879212102541879356479928065799020818481224545239803817932808311152254707480118529381666093871177328983641756225248539897010184825563033568905344174443918161845948133826503093658017593847621421624385299954776386999231007608541429754510086855593679831276471044600362581387891503813565748753035997207066021334631744069426608579320547572390561861702081170191136556589121454617253898002356908191624427003341132465478769819035567893605166117310815935862544296470841098145191292350861627739515139259201346894484241114538742506108942863653954077720587518771677008807546185717872867562700146791523824046702620220583991113510996918893801344701047817825579771461397727773829267362087500982973090371034637025036489623417918915393470807698043393560895444782074369027071171292537337124352023709464173344642077874743004462981931543512668603257882394697918621031729232601860755166493718946789750224717863510179620734641619786123533136480624393855357526890351423960465059065779457987638261274348399458416449655256739789448220403843464982044806858115947872048143803981851307295462240203871364757011227548314059778160861290902759719909910205524123765378411677216293044244979229242942815612016668027167399149677412045980356055868826043707952958883371674471038423757903145311443582760065837875643468292602964011786020076228012836710852561487131483754293580862636675814796666198546435240240683665140912736543306608925151463463715673756271921289483859736334472087528022085253188761089792571356606628280573699966036516836975757073844308218095472417073746390904495092166300598116093083759792913578045654889472869867283412260592599937771334092102616920562413413980003763222973753498828716682752669011169073055162717109205789426135032606497533907298045277967378956626718426163453780614973544986538150788386119161140508754628613863303158956799197390899250393805290796132265309998647087770458759047898334465895930499275484161293451813378118628387902837625422349045947328984553925195542932047501823688943056948145580675003471669188020279736334277167110278806136730605346462456739793486351709003351966452605317769691338496314243653200722101227171596810651489266372507426934489313386425003272559694875264065235474526239515308374698303970768895389809675133386891236123359972996724764464017857509305896983094929486652802833801844315327451548675687098001527841048355025596690141374176010440278041084292949469176936540052204751944963261657712280)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [126832664939099763261073069208130494200486827337702738736517296116077090218875690340698390]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 279 s28 18432 (Replay.Compact.unpack 279 18432 471761383899781358049465791118468105864355923464011437851138376959001335613305118467761865065232660198278253061121971330470177438698859016535649545890974546467466834610493459835378141076456883079539185288441294459906906239943403835633454969820128853337200348126980048965826459239306633750326193399714435554442797013547793020833952767065641935449739342330988051941695117298110776518309018451832926375892901739738105601585485308009407210408480862564427078865379038106770713628465948606989082151044696350005632998427661754665045052604922117563369956701309936340887173198003458537052164568953985580354021963119060400100198055625778914675742459993697302230249946298982790545874460409729643783194463818227912559522670430798361333723048931939102956378082649504869634938178539244700507368786789675937938622352030293153025769139983726874288466132216996486887776401658469358596016669900820797227961148520373378336263304402617443863779241085615954413018828561340434174189559858867298877321045728577866138325859392427196765102749085704570174272801013116917816717927936906671808423919518793274124341835989500372873528104510062767010711637750511444965768478433614740833177447505233497985201159928669685223173506294461590071144050074504220264551572112347000861481215063879632014732997570983611175230903581514741012649508356505840633094093669569284387348416135691625978026852726255432904837619540320210229197626832288662552074547844689115204113077169229301857100144988967920390360756586130)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62422707041259838368545930790255876983470250519382572085980219213132119408648 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18710
  rw [show get s29 18710 = 62422707041259838368545930790255876983470250519382572085980219213132119408648 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62422707041259838368545930790255876983470250519382572085980219213132119408648)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62422707041259838368545930790255876983470250519382572085980219213132119408648 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62422707041259838368545930790255876983470250519382572085980219213132119408648 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b120 b124 b125 b127
