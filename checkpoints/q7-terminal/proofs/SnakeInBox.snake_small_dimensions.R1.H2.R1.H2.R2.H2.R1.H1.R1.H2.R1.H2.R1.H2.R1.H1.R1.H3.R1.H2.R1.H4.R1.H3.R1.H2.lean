import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545744547843))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4276487)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 44535120011273)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957888517) (leaf 663578176264681548157429039108))) (.fork (.fork (leaf 4243725) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 668530540958600925356526526474) (leaf 668530540958600917659877982214)) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 79716807745545)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79720029102097) (leaf 673463561658670717739598970888)) (.fork (leaf 4342033) (leaf 15944596496389))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 4342037)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 693292364427837485998026162184)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 4342041)))) (.fork (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4210975) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4243749)) (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 95111849812011))) (.fork (.fork (leaf 95115071037483) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95115071037477)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4309293) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4374831)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 4210999))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 4391239) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4342091)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62127843434513))) (.fork (.fork (leaf 62127843385361) (leaf 831958574674898568059919368208)) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4211027) (leaf 4342099))) (.fork (.fork (leaf 117104230178885) (leaf 64327135043605)) (.fork (leaf 117105840791621) (.fork (leaf 117103693176853) (leaf 117105840791573)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 10, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 66528305946709) (leaf 65427317907539))) (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)))) (.fork (.fork (.fork (leaf 4211031) (leaf 48934106603545)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (leaf 68725718605909))) (.fork (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (.fork (leaf 69825364418639) (leaf 4366867))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328745918563) (leaf 64328209031237)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 62129454243913)) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 70926621089897) (leaf 67627415068771))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (leaf 64329148555315)))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068411)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825007) (.fork (leaf 70927023824959) (leaf 69827243729007)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (leaf 69826975227967))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 92918464454791))) (.fork (.fork (leaf 92918464454789) (leaf 110512261177481)) (.fork (leaf 970605443289509498214958530568) (leaf 4424073)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 98416693764227) (leaf 117110136348821)) (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271996146404661023355322390) (leaf 1005262323854377006304043515926))) (.fork (.fork (leaf 4407703) (leaf 4522391)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407060602907)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)) (.fork (leaf 122606352326811) (leaf 123705863954577))) (.fork (.fork (leaf 123705863938193) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 99517413531813)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))) (.fork (.fork (.fork (leaf 4571559) (leaf 101716168335497)) (.fork (leaf 128104447402121) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384971407)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96218744217647) (leaf 96218475782191)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)))) (.fork (.fork (.fork (leaf 4473273) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076506712518494186946630) (leaf 4587975)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 4587983) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 4407763) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 4473301))) (.fork (.fork (leaf 135804653068499) (leaf 1163737994057486516208356474966)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 1168690358493065901385463300184) (leaf 141303956119769))) (.fork (.fork (leaf 4473305) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245066907)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 4407775) (leaf 4522463)) (.fork (leaf 4587999) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606032564323) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 125909316706469) (leaf 131407277777123)) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 132506789404841)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (leaf 130307900334283))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 4489711))) (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 135805995344083))) (.fork (.fork (leaf 135805995344051) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1242968575345848894931856703606)) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4522487) (leaf 4555255)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751841) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680)) (.fork (leaf 4522497) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 117107719839761) (leaf 137998441078801)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 13691347020)))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 11275493416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 13691543628)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 131953475846196) (leaf 136351522422836)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 131955086458956))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955220676686) (leaf 136353267253326)))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 2302099) (leaf 2629779)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744467) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3137683))) (.fork (.fork (leaf 3285139) (leaf 3580051)) (.fork (leaf 3776659) (.fork (leaf 3940499) (leaf 4071571))))) (.fork (.fork (.fork (leaf 4137107) (leaf 2547747)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3776547)) (.fork (leaf 3776675) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 21543321640))) (.fork (.fork (leaf 22080192552) (leaf 23019716648)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 26912030760)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 42 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938562600) (leaf 32280739880)) (.fork (leaf 33354481704) (leaf 34159788072))) (.fork (.fork (leaf 21543370798) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 26912079918)))) (.fork (.fork (.fork (leaf 28522692654) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 34159837230))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 24764645428) (leaf 25301516340)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 30938660916)) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22482960438) (leaf 22885613622)))) (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (.fork (leaf 28791193654) (leaf 28925411382)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 21 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159902774) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4169795)) (.fork (leaf 4169923) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 26912325708) (leaf 28925591628)))) (.fork (.fork (.fork (leaf 29328244812) (leaf 32281034828)) (.fork (leaf 33354776652) (leaf 20335673422))) (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 26912342094) (leaf 28522954830)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28791390286) (leaf 29328261198)) (.fork (leaf 30938873934) (leaf 32281051214))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30938923092) (leaf 21543698518))) (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 30938939478) (leaf 34160164950)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 21 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859556976) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 23020306544) (leaf 25302007920)) (.fork (leaf 26912620656) (leaf 28791668848)))) (.fork (.fork (.fork (leaf 29328539760) (leaf 30939152496)) (.fork (leaf 32281329776) (leaf 33355071600))) (.fork (.fork (leaf 34160377968) (leaf 18859622520)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 24765202552)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 25704759420))) (.fork (.fork (leaf 26912718972) (leaf 30939250812)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545744547843))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4276487)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 44535120011273)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957888517) (leaf 663578176264681548157429039108))) (.fork (.fork (leaf 4243725) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 668530540958600925356526526474) (leaf 668530540958600917659877982214)) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 79716807745545)))))) (.fork (.fork (.fork (.fork (leaf 79720029102097) (leaf 673463561658670717739598970888)) (.fork (leaf 4342033) (leaf 15944596496389))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 4342037)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 693292364427837485998026162184)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 4342041)))) (.fork (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4210975) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4243749)) (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 95111849812011))) (.fork (.fork (leaf 95115071037483) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95115071037477)))))) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4309293) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4374831)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 4210999))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 4391239) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 66527500640329) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4342091)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62127843434513))) (.fork (.fork (leaf 62127843385361) (leaf 831958574674898568059919368208)) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4211027) (leaf 4342099))) (.fork (.fork (leaf 117104230178885) (leaf 64327135043605)) (.fork (leaf 117105840791621) (.fork (leaf 117103693176853) (leaf 117105840791573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 66528305946709) (leaf 65427317907539))) (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)))) (.fork (.fork (.fork (leaf 4211031) (leaf 48934106603545)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (leaf 68725718605909))) (.fork (.fork (leaf 68725718556701) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (.fork (leaf 69825364418639) (leaf 4366867))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 64328745918563) (leaf 64328209031237)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 62129454243913)) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 70926621089897) (leaf 67627415068771))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (leaf 64329148555315)))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068411)))))) (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825007) (.fork (leaf 70927023824959) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (leaf 69826975227967))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 92918464454791))) (.fork (.fork (leaf 92918464454789) (leaf 110512261177481)) (.fork (leaf 970605443289509498214958530568) (leaf 4424073)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 98416693764227) (leaf 117110136348821)) (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271996146404661023355322390) (leaf 1005262323854377006304043515926))) (.fork (.fork (leaf 4407703) (leaf 4522391)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 120407060602907)))))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)) (.fork (leaf 122606352326811) (leaf 123705863954577))) (.fork (.fork (leaf 123705863938193) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 99517413531813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))) (.fork (.fork (.fork (leaf 4571559) (leaf 101716168335497)) (.fork (leaf 128104447402121) (leaf 128105521160329))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))))) (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 96218744217647) (leaf 96218475782191)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)))) (.fork (.fork (.fork (leaf 4473273) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393151111) (.fork (leaf 1124119076506712518494186946630) (leaf 4587975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 4587983) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 4407763) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 4473301))) (.fork (.fork (leaf 135804653068499) (leaf 1163737994057486516208356474966)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 1168690358493065901385463300184) (leaf 141303956119769))) (.fork (.fork (leaf 4473305) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245066907)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 4407775) (leaf 4522463)) (.fork (leaf 4587999) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606032564323) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 125909316706469) (leaf 131407277777123)) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 132506789404841)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (leaf 130307900334283))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 4489711))) (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 135805995344083))) (.fork (.fork (leaf 135805995344051) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1242968575345848894931856703606)) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4522487) (leaf 4555255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751841) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680)) (.fork (leaf 4522497) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 117107719839761) (leaf 137998441078801)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 13691347020)))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 13691543628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 131953475846196) (leaf 136351522422836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 131955086458956))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955220676686) (leaf 136353267253326)))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 2302099) (leaf 2629779)))))) (.fork (.fork (.fork (.fork (leaf 2744467) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3137683))) (.fork (.fork (leaf 3285139) (leaf 3580051)) (.fork (leaf 3776659) (.fork (leaf 3940499) (leaf 4071571))))) (.fork (.fork (.fork (leaf 4137107) (leaf 2547747)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3776547)) (.fork (leaf 3776675) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 21543321640))) (.fork (.fork (leaf 22080192552) (leaf 23019716648)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 26912030760)))))) (.fork (.fork (.fork (.fork (leaf 30938562600) (leaf 32280739880)) (.fork (leaf 33354481704) (leaf 34159788072))) (.fork (.fork (leaf 21543370798) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 26912079918)))) (.fork (.fork (.fork (leaf 28522692654) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 34159837230))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 24764645428) (leaf 25301516340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 30938660916)) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22482960438) (leaf 22885613622)))) (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (.fork (leaf 28791193654) (leaf 28925411382)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406)))))) (.fork (.fork (.fork (.fork (leaf 34159902774) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4169795)) (.fork (leaf 4169923) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 26912325708) (leaf 28925591628)))) (.fork (.fork (.fork (leaf 29328244812) (leaf 32281034828)) (.fork (leaf 33354776652) (leaf 20335673422))) (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 26912342094) (leaf 28522954830)))))) (.fork (.fork (.fork (.fork (leaf 28791390286) (leaf 29328261198)) (.fork (leaf 30938873934) (leaf 32281051214))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30938923092) (leaf 21543698518))) (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 30938939478) (leaf 34160164950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859556976) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 23020306544) (leaf 25302007920)) (.fork (leaf 26912620656) (leaf 28791668848)))) (.fork (.fork (.fork (leaf 29328539760) (leaf 30939152496)) (.fork (leaf 32281329776) (leaf 33355071600))) (.fork (.fork (leaf 34160377968) (leaf 18859622520)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 24765202552)))))) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 25704759420))) (.fork (.fork (leaf 26912718972) (leaf 30939250812)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,29856974738307892275596510602104835,244597423605448176702958263867608043534,249914984625695158228834904699001540630,1644360053834124907879560590187592116539417,200727545178449032575217684647669960735,186104251986542214890497141950568992801,186104251986539797038821883895200616482,204715715923834479875035254791665913893,22717804197570936019325552790081575,2795589178279578608743152335584827031729545696354209435691,38944762041267400733681391961641006,227315350190570389196951895310477332527,4536095224758256227553485590576,32886730854116157514563312765433374896712696565812,4496476306026850073976747790389,25151990491887668129870123727786040,334986226631124635566015799560618381370,38944762046103104174287087970193470,22717804196366732980586534314741826,43567269502090665129625028923592772,4753999269073820604872522731589,22717804196366732980586532435136583,3169205089899514502266808701000,139864739913,140940972106,145237708875,3644650234838908657026756776014,281815159004971260743622292214492958800,3644650234838908665822849798225,337644682622678749505226878858565652563,147387617364,42269670743487100654289191162679383,29856974738307892383682901658996824,146314006619,139865002076,136650199134,310729357443093595971653729,3347527697054309484932488564834,42918648374063510722972253082226793,3723878398533872701730916634733,30506011848043778176203174583111791,304675872088281061843701872,47375869029320258097265,10397551317006367000822953176407099044461141174114772586613,212692057929625910616795628322530791543,329668097554835392535778668967513034872,39674790119581311752153971198857356,3169281252668872079474821173402,25962752021863400093065534578921644,25962752094399687139706233443356845,265862232723678548598829126245079847165,186099059659935641976475227023529480456,3169205088866370713557492830475,265862476172014914599720371987679809890,43162096766047774152942870219264355,751328401830199965595201289394025873053751355124289892,43242750948432238402841872903016806,40242836255903469238386607994999145,29858083935000943687662457752916331,41216362200273177273388948142854510,281816538773338266188432059822844940655,201928655776993104363728580397137332198390068110704927723150051422615917576237379752759665,1646051404219789537654347582644274349676413001633689372301189207557001618378149083893186826612,15553690544417929896327797479316139307553097542705521434443738733217874484918158441202740989038966,3723878398533908730527130325369,265862476172014914599720371986606068091,265862395022569459364472591800288678273,32454242362093741088905258800255364,2003742094175831478059071972453712238383497,22717804197572706780649241734025610,25962752089563983969351706162401677,4912455596463784758257670164880,2911758289621937579575088451985,37321971159045143031472553543995795,27586176845448406409550848368185748,568963797014870003817849846212816091780067428410836760330185327569458043316580717297380281022288013070742,2341300881777161219535163002771723456516503,149533594008,337644439194159096572332202881644892569,244597423595537402833829644264231375258,25962752089563983807211123655053724,3961659608259324773984574607775,42594189297145527381072347183255969,329669314529129430118844100839923421604,212692057454238801643915383324452229542,2269384412978142290908221185188907713303055347921528234491916528740827104513785447452376863143,44542568424457712653901311507501481,206045106198739534249954757431967027627,1644360053834124851059899494347431228150188,212692057454248473050364196373801210286,41945152189828673927506035142103471,24649494113402478128651502245751398926422119350600470274179188892970473679683454800304,312791456391268754681830207451501694117983441194810330059120311446759728204145926707801691078278651177492558119735729,3268289863133308068728265839026,40242687689799242288995239051301301,30506011848044368562085525836173750,200727545010068633427437175704557556153,2236791837356790513527926054174357662726231853622873254481738281551157003717572060153442505147,305741993383089884747231710163694391741,11280364530980378038400388012060403033425221266563219853760,305741587804222453912633502745214980546,2911758290802529200292499755460,3941850149484205748954369036741,4476666848432088471460024291782,65541145386211719951173275308421673497384438229460624076755645401545383108236275135702331595950475054056689406407,2674044785497858175912212894152,904031575804392245143645056591249485087655456158093770,148460835275,24502874146735860711267074377716172,5031294213457524220588436394445,244597423595537402833757533893366813134,2191977045877431841341478814130193736193343653337712793463409835340218229062067271178711241167,568963797115022923582979473326203823986895887255314594589542387249828494002765187312626114936990453240275,265862475865002157194043504385235358167,38944454997077333451023074685096409,380176407275923842260080016913644009504578146004177370,25962752089563983933327306921513436,30506011845625926320801136804270557,206045106109543777467506061348937241055,32453915510862602248077773164024289,42674843479529991630971349867008482,41701287818554711450621881805279715,42026539283492755393969886039511524,41701525532058245126122195164402149,42026044085716671852905351184978406,42837340469862738669863241236419047,42999599746691952033254819246707176,42026776996998060064994266326372841,5090537596238480848177512911338,42675318935560134062768136188400107,43486615319706200879726026239840748,2191977045877431819630020249029351343183099548962222656967743191665360615122778652617407762925,2273458484930811263080758076565726469625158284708860106993188809639535867113312120864743657966,2240865909309459485700462945551176419048334790410205126983010562449865766317098733565809299951,2232717765404121563066847727898381299414373021211031518476132644327305855057334005302379188720,2249014053214797451756995293405656324702784768360359008481221767922140905455440698951846367729,2273458484930811284792216641666568862635402389084350243488855453314393481052600739426047136242,43650063115697820381099150053544435,45110396607160740651623352146137588,45110475893359959425771834543510005,45434994447018386152554990564086262,138791064055,138791326200,138792374777,138789753338,138790015483,138790539772,138790801917,138791850494,138792112639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15026341189651099008999372802578493836851322051323347420997431524587796725757942563354183160813267427435573324153675087887294092370424572731232589546971147662374875528782914361613881799205089607935237512991171975707786243889479981003684741075239560153090584168038207783483570930595670564194614990004092749351927330086664226154453228907519807419739649746672064694567387893263335702181213444216785163289018005208608433209688402688159320698821536829084013187326511862628849711921509779455078668132152883769846873369537459210880811904166890388266321830002409602330901583869569781614425764296733287121929174411650953678003450517842781621901722238582245900581048373401202125167797895143745465279277986128486238305259867060895135790644356859259720738101977697531831730309750471817510037908153883017289502971894364357406687344638079511731647507542726284632609082798597604141557695186950020259311616044895087274562866633583732503888901139311319701458616218642828518632080713384653059961783196395813629332205943306409047098200297147055332427861131942975916694659630234727576758698494709916874317399570872105944245265049219338132880352886351390451541018851489700682344640792510116281631575955758085020688789493959398795939943040782701502099348481436944222779847390321715720730500878030025624683305797979931345910291669102514593921584095075314184237089455956640240052085773400193178846482804564682294006494300189251701154045536225164172932827055994959540117815058049227603410278876086045670766361155424219975076864612984225825760823861250629596598932540773342204348101932244160543172148736878790875357239749731922112525080725009942916269229525663389138825170054400322096341166271245327451093369045416428337819267539314106801970068884185620548085447327314730153845086864208540573716694404749646670529038212413797697137742501016216246354443604810098967305577625065997047126534623981280667301115051154973296716509476765148705073911194035171574003602384702908421370103442973109179827465521591180921684689803662314145797954829939310582372866313810761055788550343363224640401714126885240592545427734270610829177802193930632717112531683506203408913378000718763773031873296883289533573592057075939425883092376546783218866697142698746976060668629626843448610834041602638671526583922175266589453165501289030041464621766780617250568597768327189771196555201742309289008297493050319637045546057441315041580612113190668570713160166594634382293715909559726363933322759616100405023487095566791969658148360818390343060841399910717517736456016895750582902936413391303967720717400680913397599333533905993491371196472760194371031552131860191911137511584647003356663835027050897228427986481841531864228834722106237449374984464435351327723742710453417516541434261452178803185686750139867311308277594772585062966274657025141668559351100946416861896016448831995860012562726086715355353882643642686246559924684250857301298101151585383392395219823272664526045016884130294542210143428603576620635689218688108526354857101889797763681735866013939000228674242367775769173121286788513936076544061874190366178769948389097314376250417035194137261791298243321689489940662232478812540916632230279228569302868343549462305614553779417217393099398191907283315423556797811084087183874438376029549651353191150147202593719877688310816902262574379288192851907950043499708292366683875985976102375865875143165165279752500697064248308194940812672996135945086542086246560234868053988585545388870766207499069799472167549492868315453541363029810149163512594010354172212025613007064825349432640101209936310681796892789961904199678130880777309785502947661386854214140349937356494)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [138792243712,138793685505,41944676733798531495709248820711938,5120248157181329974775091892740,139867361797,139867099655,42269433000960491897992718200410632,42269928198736575439057253054943753,42270165912241880110081633341805066,145237447179,145236660749,145236922894,145238233615,145238626832,145238757905,145238888978,145239282195,2204199261735438736147630923159807612149408359324218274471560034361486902921358672854508147220,2204199261735438757859089488260650005159652463699708410967226678036344516860647291415811625493,146312172056,146312434201,142013141531,142014452252,42918232394773811676058716882440733,42918707850803954107855503203832350,143085310495,143087145504,143086883361,143085048354,143084982819,143085179428,143086752293,143086948902,143087211047,143087538728,43242988661935772078342186262139433,144159052331,144160363052,147385389613,147386438190,147384996399,147386569264,147385913905,147384341043,147385520692,147387093557,148457951798,148461097527,148458738232,148459917881,149531693627,149534315068,149533397566,150606156351,150605435456,150606221889,2285680700788818179598368750696182738591467095070855724497005652335662154911892141101844042307,2285680700788818201309827315797025131601711199446345860992672296010519768851180759663147520580,42269848960903835281478738002481733,41945350216704183943947613135671878,42594387324021037397513925176824391,41945587930209488362755018442871368,42269611266746657269405941041074761,44542112777886345611356556604084810,45191149885203199064922868645237323,43893095480028267547037878207058508,44785739406633699313910045381366349,44461379309302662587322272380752462,45110416416619516040888584421904976,44217990394058842542234905365320273,45516064608692549449367529447625298,156864157677295512735930502871948923475,159526507950930367488157768059916390996,156865618070208097541899280269200265813,37191878787283050467926,25963197756440607443559670334100055,40242836246231619887554211526120024,24649494113402478560025461474259928246873787611170035122454840261549794626005539525209,200934009304173527545696726397006146200734008988487472204735010688110549118426401842434650,37159692081219635016118158491751003,15553690544417929911155517723325012139381692978079328602459284350546283542362903190821936997110364,37322020676646271670718814619046493,32291636424574613711617968346075742,3169281252668908119266956415583,3169281252668872081673844429408,4417277155666058993050818908769,3723878398533908730527935631970,3723878398533872701730916668003,3723878398533908756916214698596,5070913132336882697309108834917,3763492480381300689683561189991,3644650234838872628229737812584,2674044787859293618926168248937,2674044787859293621126533812842,2674044787859041417347035501163,4753961791930654664802058637933,4753999269073784576075503768174,4912455596463784758257938600559,3307908780684068547398021354097,3307908778618033211142551573106,4674761433972263605541853205108,2733473164185317259833700913781,4991683760158784831759117455990,4991683760158820860556136419959,4357848780225334956892925727352,3723878398533908756920509665913,3248480404358026903088705835642,3347527697054273456135469601403,3327718239459457803828832244348,5031297842006212819711761977981,3446541139975180761164048896638,4991683760158820886948710453887,4991683760158820886948711502464,4753999269073820613670764810882,4753999269073820613670763238019,4575714142308998702820921643652,4753999269073820613668615754375,4912455596463820795851050586760,4912437462133768681051288769161,4892646137688395506226247963274,4971874301531059630702224675467,4833217762395335503453115126412,3882421773158037992859834126991,4734189810298395324043813130896,4833217761362263787724288037521,3684259480983130226464554357394,3169281252668908119269104423571,3644650234838908665829292249749,3307908780684086572791647113878,3307908780684086572792722690711,3248480404358026903089244672664,3248461060364195340917863092889,3248480403177309174984658391706,3248480404357900795702069695131,3644649025913053013600563106460,40242687689799242252902669551702685,281816538773338265745710202053815702174,25962722379003041012127721604518559,25962722369331634563314672255537824,29856964829951874714095794441851553,41216391921713714539212265485669026,30506011848043778176238358955201187,568963797115031078192815407667154904847422668547557607988257344593143988679652980398081635198207376790183,1269232338501753784280145374108639786889889920920588968,265862475865004575045682733644121641642,30506011848043777960030395153748654,16414290452791072162805967550126167650863583922,30506011845625926320801142173078196,81323718502230437253534864462957522391689368443873105620053853584599239737384368669043227658648358746122441495224,265862395022569459069324686621476655802,265862395022569459364706811967606887099,29856974740725743986936147869995710,265863855375867962913309200399693517503,305740289611161949215212099532488086209,38944762012251852933385782236811973,3114405128403832712753000328021233302698056496500839649991,212690516020836410021178806148493480650,353584951541336113086410922290035364556,2232717765525731053199826569145761927936435652217469747897077276706324133993641316008174850765,25962752094399687247816819930993358,25962752094399687247816819124769487,25962752094407951443202838046872272,3961659608259324773984574411473,253903155390880393487528392235268412114,25962752094399687139712835882324692,38944762046106646003185838929744600,25962752096817538851017283140588249,212686865177187307444816908431369081562,2285680700788818179598368750707702676637085004589273347530431635233452994415661091234150912732,40891873368057206742228918752416477,265862475865002155865607695309296112350,265862475865002153651944363268621472479,32453885830526723783090145503744737,41216391921715633288841700593537763,305742967057593103798700479629672977126,34238985495089327422093531833012967,37159860451945310204367207345001193,568963797115031078192815407667154904847434188485603225897775762216177414662550771237585404148339683660523,2253088125167466402218073619693152626060261510290618367520253388043782893619447703935216554733,2249014053214797454472970569729384874709153181911514045858449917018454513521257407125144769263,32453905642403350847595833979310836,265862476172013705378482625205320028917,751327671079381300143742187551609514912241527158018807,4660951431161555685877735385405822646039321365554748704897706217744157792900903157874846299672372485575971577,40891873368057206490011954241606395,2308634438760962176933665933857890873119484,4575714142308980684023291908862,265862395022569459364706778965074809600,2373973971095984761285114265297955621311233,212690516020829156466243086382749717250,41216391921714895220887385137386245,212690516020836418285482280756957942534,34401432955729326045929113350574858,337644682622688423272516633379289797387,4912455596463820727671933408014,40242836246230734317731287641002768,40242836246231324307301269463536401,3049094187148236516265884678856758157972246,253903155380974455616898176337311634199,40242836260739172444787531461333784,38944762012252443247225932884710169,3248480404358008888690196353819,88431287059663199562113333663126607758584455467804,5358087406120805716087221326622,397739251164516792961962785,19148842992262549350840910433325858,99062616867,446096283949101959950209830,2989205819798077798507227785252851453858599,2204272368433508889510077371060685649842760412346381650215469899791833371506364586362881741609,138253991962742876746046859520825103147,568963797315279862810765022778570535314033817710828700012627854394297557710399287107904564605348758721324,19148843016445345784024781799428911,2814898825899734948486219871193763530478384,26449272401930184010181749831209777,37484250253796350409202511431045938,343615741612568149783125404800753406772,249905249059174629048298761330619093817,337644682622696886934710375181049500474,25962128096455789640779783964758844,285803329829580036330057194135986017086,40891873363220765341772897511543615,82526172304610639866238738377857104341762673396100861855703566945642396179821023083201022403511545203849364804419,29856945013239396436858044321010500,29856905399158139304706844298580806,25962752096817538851017280993006409,212686865177196978851373818865549480778,29856964834787577434037588602557259,3644650234838908665820970750797,22717804196362452921568692107744081,35374384433056663080426609337602900,30506011845625926320801133582127958,22717804237470210811408947867816791,107069113233770075964654000251119853755270839671903934306423643,354244615769565360657607717522465985373,107069113233770075964654000251119853755270839671919328006083422,3723877189608053087101741962080,539746387497260025930386816404320520631783422925687570998591853414,29856974738307892383735682780533608,29856964832369726425382651124257644,29856964829951874786206165037912941,186104252313358385261837534523937788782,305742967166545125882749791263095395184,244591987919657472651088141645614846833,1377018814961397298710094143134070100016189727008232307,252563705030939839788697532302248219512,25962752089563983933305310782460793,186104251956814728986137381747525161850,22717804197571231167230731606037372,32453885800303577860326058170487680,29856974740725743986867969826722689,350936555684355638941192705867319153539,25962742176372263093350481607529348,29856974740725743986942745207378821,41216391921714895004714603023602566,354245183993957794326849152608494523272,186104251976621769467129513556234736522,25962742176372263093370273354126219,25962752079892577412450068075025292,25962752096817538760938691644265358,37321971167507476194809173950993296,3723877190198438993646545802129,11280538133259982205459231384879482356524236259778277806994,212690516010925636152086164764332397459,3307908780684068547398826660757,25962742176372263003291684005385111,244588337076025294150126596262206149528,353583896776796470836774495817057768346,4660955911744665424254986754827204898407670632316531196306286533350884178988405660812147564521447267121271709,281816538684202956582497904731738084254,10691527065739337668168565762784531091430911583823256097696,186104251976621769614739479548425147298,305742966938749651101484358611524522917,265862476172014913714006429475520648103,212686864563100137711684613937781183400,34401432877147376757435356195066794,455767690506018993347859373,170161630516349590460695502751419077554,4912455596463262281318677255091,3194238792169656856116617585178457730817156876218386478289091240715610318208537527,211377797268779048356122012139749985203304161441910427070935273157276791683428842870707129,25962752021862366931282220647486395,2285680700788818205832955801629689015334952801348217261511031072012104301642492634972254147516,204715715834672573900997489475398570942,29857420400348812579478538015904703,40242836246231324739686423089124288,3723877190198438969444136555457,206045106109543777467506034965490144194,22124680549787531966617639276617321827729314755,30506011848043778122126993704915910,219332924006678526883104638174404875207,26286993318060046896767398479762376,204715715923878001794837172006498735049,13732644744760477662857886165045544297675492750495447061452,904040344814216246511890287541567807235314452946588627,2308629781919647840565619933301245562065876,29856974723800044570442618959860693,4912455596463658604682418623446,3169272790188170816862733472728,2177923469780758495919401224712934495097819,27748455833809861944499745350947805,40242836246231324739686416377222110,40242836246231324739686415571915743,3644646608061341673967591003104,281815889647099267244372945263656178657,1676348235444394245954088388606550823215453091420083171,30506011840787713996911622384948196,30830530399281401352353118770598886,30994037522090575153807239197201384,4912447133983083493446827643882,30830500677841897302371705392894956,29856964820279139541230102888584173,265862475835275876673440246468148990959,29856905399157844589160423312856048,3169280052597579674625787073526,212690516010925636151978058582066205687,3723874771756197643273661879290,246647727029992911281099771,212690516010915964745421159140854600700,690826548481611148966382215758394177341995098133311460480823563568134374741342864978090315315802133322713135617414143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4273098929694907713023002587074294790168108960776968741263281109611198693019525449461317848859557264046084409888758731984323174905296460968563811402280948682622902965934194885850210217233164367434188760224016912259681481727147646207487450898192889217071043560688360597269901424976335870537476095737262582517634211975243623842453712621974850009062452465567193367768702615484355806589178531172850928762127259526228233714615441726998106237470303381197585480130169161459831463582214126785603080732435340721741943705919454937208146809876790173569644082498022564130238439323529990473664249944243994709513575038870371136173316033958385764931040965403835439839193490816249568953639551993019396584958513711760444466827974617125301003697078818952858670221885676836625771876122338459782302045720992172154138519080424815329617951543572078777555925898599764677798471606281420472258185529700680275591993668097520863549592406801852578266798138471685845170933381249458942870384764149510061721150815227332783671340923526922687400095128261681212930593451760636958860525046989107666822894478614406171108403005605478877247543885783453089392826041141173407015810688125412215078847614088203365168606614236503608784691430363494587239689473593265894426135881903919779954317445938283597252787768736953619302490446630939679030903590921495357051080738112027125156495920665078536940237664493450098758534903250974599591430645650549950585991743861136772614187889310096419022792406293610068797372604920012070980725646911641110743339969558992729836191687739350392837313627206922911344149405811873723005725603322638940871769774077980484680680598686739807542729323677965193004952351847316564694791477374774448291372639733773131874540332778813276863836986075012611623856179806657383686895938191860528937013233235412942093060179908435155873685164161817781081394726358033320058507933725657997208227572631066639700348277591470885227351477228745725411526587296320636599457635492544504033622960434937510839912446057876065654738209311463295747524710532680595501278256272489831682360984172895520754426028119271684992264397202870069179688404120787409226334685260882726529527397199515927207994687646763611655904868115785489520448564869054241340098531836817659508430159949960882532673645584191080066437932158403477819330891742211588000361651516372875741328619456737342277782278580143688688144477769015567271920229161394558250042053214777047062951452232542489297824636593094110119757932189461594780007409386764740652950484282753692789009789774833197797022157289354700809495785392653234872833876868829625972922278498442330816244460133972217411268313411296698033219802106525975735185113650762591013484371339912601291438956028618011931103459992181279471358029356830916205095400318214001820223914172513250242233720663004595736125879020670146233518278525309690760440355194129068657755885985746004183351589697229304500161668673964800731537118094140216783012636835101751860932225253255114267642975243817183143767493172572606647111546348570371807732884827812096832779541576441389048862634511864872467359357954308211482437271303709600788714436271159716457420170211736977295737417832394728876271129602027882658411360261537312570327311962257648416700683549580992062934494963713894488646962694749227641293382535021445842841576670302930009566601495786282582673677333483237654930143242282650235907200540969136604749458986263070603476946350943937442773322579186923742339392204435263938369294738240367340497704342258380392403227075290818667714372561295246764548542734604808008797837902948277018194845689751921895092882649690547440462347171708635424539589236090256778185702888665037064465692322775447922582136083334047075433206848625652364995370889579366124074768200840081251277891019709870230634919857457111526454239192530689077758446106295116778238350130013476039952472221958698112630158956563561807404611874543919236389644147755983237716788399802009190343278881360648767293861779056430991956819397255917988329068477199692001964499695856960287366208748718936138420043681378498141030782146402095014153895213547827129393991471811266885612034020376507489175634467771284798206746166213451811888060247378259784020921151997625059884169111815190163926262831679597152886546368129875998405050960689760080987911446396028091621852922629901097533503623487559276847752696545074041777261073975844772513202)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4753995645838190659735691203586,16415090826825700055800632573953440793757127748,2003795266946496588838275863450103894021194,25962762000337853134059480454009938,351586728002387962581041538487933834367,30506011848043777960030401059361924,25962128094038233131441306458690695,3248491284690277327364642051209,29856974723800339772459163562972300,85178064444127090759227918082405688099050111331610770401399952,186104251986504738041974677508349727889,15353441759799980340513691009729619380468690372893824574659501706793413879970849412712978742809746,1874199433690861503830138629974302366265153219219892825230784275540789614770493306971685164179,4536115777825355249546074100884,54455112777958980424853,27422946905149826026989546490664087,37159692092101738334143883918808216,1898643865285391834857851284585572770920616818613199292292393109197537123732062876196919874713,21905774902143333542426947486848154,21905774902143333542429148926022811,21905774902142890622410794853307548,21905774882800077508576728058008733,23853123972656866553195402505589918,36835133924360283479665662222242975,36672854840491326993900825301062816,25963197755239945819331059543708835,3644646608061449760358647895204,3169277634155644652601455580326,3644649027684030448490648081575,3644646608061449813135206028456,3169280050826692261144004301993,25963197755239945819309065552827562,3723874771756197649870732563628,3723877189607836879129082041517,32453915507237153225034192329905326,30994037522091017821621812698256559,5199432795414176724581936764080,5467009204911340248280034841778,5516497788721093635854842369203,5120233650661538181613068162229,5120204632899912386988392813750,5358043881839388128300522247351,5437269626206829298261298418872,5159816296010221388152397010105,4991680133381109799695511459004,69453588539462873878267214694649723549076393763528894044331819280827476076415091326171746719863968958,29856905399158139304706844298482879,29856974740725743968868964479964354,29856974740725743986867969558222019,3723877189607998975727633208516,3723877190198438934259764466886,29856905399157844589160423312757959,265862475855098636879760462186579236040,265863855375866753692341680591165985993,69453588515018442162208909353210863271462564013091075600621991979622980563198473030895980922157176010,30506011848043777959997407119578315,265862476172011286936547585587996529868,204715715923878000761675388690687988941,204621648525601571337586618223614160771671452456144,9927211731229301422550642634638369432468813700792488070424696026999379150191853819543541892713166468161508561,4660951431161555694031351060601266942392531458682953679466491912277411047012206194811947231411175101609841874,1256566253950250948898005646775728869241140796929462275968389113565435272817797095582781236047968714888405,1676260544721728074391595157167801099542558120644515031,48552154674371923907800,3149774629902527437073966326935121574201501202106780501697939528456571676426802393,55635704398676391728346,27422946905149825990960749471700187,41945072953197184699051416328705244,43893452080509369971880380652950749,45110396607160740651623356712457438,42269532085732840175766247762400479,42269294315407874408901713030386912,3169280052007283877461758481633,3169281252668782003083959244002,82526172304610639866238739374385537650679632744318585465436161620141285764070828937723515938478532047508605801699,1796775313462710492229787414868481536005348,13069576964273974769410437655799813804353867091960876078310,4753999269073820613670762747113,15353441759799980340513692334945774765386340315377203527088545697557139561622723599913433283990762,186104251976636276724538826298281399533,37159692092102476203906832300872942,37159741609704047619117828265841903,22717804193947110634070183063885040,2373971973440353332822661843203198518170866,29856964820279139541230102888486131,388070205934956382462776566,101212263671,30506011840789337598651277476893945,5279133646005376947520297604348,15421809464636775289148496988689170163332880585249355480473814551662805121001021281533,364893450808846872976452720832508138751,1547629763457461005898489811712678171299861849355523336,20562681030476284770780272601142349350667851027,40242836246231324613532849448195359,244591987919674398055284646012853327136,30506011840787713942842038577435938,1882543290307995109984180019817272538526156022179585019192346135595178211693860131,41948588736767976602444545603507493,99063207207,186104252313341461628114156462893438249,30506011848043777960028198278010154,3723878398533908756912188167468,30506011845625926572969730588185902,10397712945570617615945725303490012755056937134997428770098,16955440186377570170211019391865239555545300483026356124111960293914657517253187197773254572676403,1882543288761976942027951929141731136312622889759169601907352605780568170165998900,229802647553952258006896817954117885587194993990758756830991132407183818134848,13350953913623580747805650743189166680373748398595354667444887630097983541448860757540813962483009,15421794621538115162996420492257128997585487206012499743495117436709459195603056366914,186104251986504738042100789293032379725,417060498474768548746322494677140931888334261571160692075936986743753732298066,16020945858162050577516143878617340297702772546229687502268970501243437507634341923279192015541587,16020945858162172009143295409182078707349573652575992556922212528793862718391523571938141043201364,1882543288761976942027951929141731136312622889759169601907352605780568170165998933,15421794634203095940990407744245218180728366278992343264546703713469580062047404332374,15421794621538115270872414488226409448545759666984341669902647974511577783927636268375,1882543288761976961768984714880645927221129818483139274324331505941436110732039512,1882545100663668858538634126169862722652353245053784599277204405436606400397350233,1882543288761976961775211820529397884878909552016631533652074645628863624975783258,229802647553952263430533450563987550563534862375046664905173575671437538923867,1882543290308129913011738763747175938462613409632336540084974975712309042112927068,1882545100663803661563782463033377637175497689368024376266049941063063041563465053,1882543290307995109984180019817272538526156022179585019192346135595178211693860190,15421794634203095940990406539041684986485659622520774008674751821817334724952777856351,1874199433569266839607158443916762402796213004820236489388176095820004552592238780441917429088,15353441759799980340513692334945797804258389479750951177109447469427247969952689721360940543022433,15421794621538115243892719757715359857635040522321407363752457568829660115972798584162,1882543288761976897592498732680133718730312282466818181582883086915231867619546467,15353441759799980340513692334945807677285733406987204106924542813530277866367883522840120634676580,15421794623347587574972263346695462318535919153152105731205727237439184033123522090341,246687747053888378819812331959739278117096832384739209272564293895108043951015551847667046,2069754887418972188015773073363992234691953411599808595771532193600419642504733311962106860903,1629755116409232260776704780132511804664963598254611107399830531280408768915561956206665274728,16554934467505795885399266291009037830040680710642325252560840766919469594582313660420793201104233,228784110543136058487416831136295724671552857430721946287566769378933923869032608021910890,15353441759799980340513691561950216836742589214294547531897692139006072983284589344637407569155435,1030391952416250348193284841171817824080128431648361671835421153811086697023954556405654653750693461497196,1629755116409128509253509047543764669709890921676958103713534441284907794474002955191064499565,1874199433690861503830138562556332335895709777078183220577590535259424072880520639592170034542,2069755882126168233667785188400801483501246331157639182952727146960323430315345858945757255023,1629755116409128509252846479891180963002632643534731772698690128581643054559726562988087842160,1629755116409128509253509047543764669587282296383374898776716790341744836721871169202611328369,2249014053214812279480662581933308583111410872985959303347001623708794809283181526454316602738,1629755116409128509253509047543764669709890921676958076488286306634238144501786216436687443315,246687868492935270649780343761150063908152662020353804414313505695471267751047789850432884,2020867018694125737162338008442049429485606534562319517581863838779413875469413517023326803317,126335341606338293392638737985925848959376806677334183746236328694386343288175610315969910,229802647553952258006896817954117885587194993990758756830991132407183818134903,15353441760795537439376496319330632350221964618749722015138549486346573966174410913547806489482616,1030407809984005022542816817749620393737620157762938513364793455371901686345262607645502263597037530158457,1629755116409128509250748268121913817821566273887574794737054265928354732731379485649939174778,15353441759799980340513692334932317830924814159853617669565937654090429397741419435120388737897851,15420191354672630197394301092172935189182480986433200121868292091932919108202602153624750070207868,2020867018694125737161785841744740435175670322013678601506271214900401629485123770486600013181,1030407809984005024034907943784744428270699368572577503597827058191385597386732776600589436152462982288766,1955681867451437012834874927868791859541399735324410642296924269287476034641861006699776480639,13350953913623580747804746117492000147597001750274974560800951588844911592620893983684844589979008,126048867998704859778620934724154416655832192310913437206753690997395098409325254069399720704655267201,1955680872622809332794326792089303296824405590879765260739887300739653460588814188925590214018,16020945858162172009155960389838733178500891780087257020976813423019662217526875299787067045483907,69298152991048447407829529009767128886061699903286033901284258442195658773116536577287632915883138858992808793476,13069576964274287034289060568319288050555597470766064571790,229281433779531369019706958047340478285574092048674742856981276593691439164626864326874546,265863855385770274006606708392927172021,126048801236874839409364220369867088414891014771254934169658587932402356922752387833494954736077280701,1032591779732478684439933222918350565901872393278355946716188338826952074200735506964268902408634654365179,40242766921589124758391021220959740,18724296301858223648332942833640723873952658712595064137324977368033675947870406342488388373616127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6135263616340616814630752825236530110502813820876578788186622453856065450942644268410438971818671025590790559787356947400976322514592293645986137104423024096600981177595141428269062451673920350079193464988955245278306438889274471626045189127859953723932531703214298506266151198190817586775549619106969005458219039808737173796559013175138023677455341460431942501931593270417229370188185730814117890843081185303976365170730028448661025729449350063123387765294821556023482700637051696859297933206533441466489718069029105818801203009698882240153901506728750465751164745101429298478211104796524082768967599031764933406282562297112052471018891973801312288839346869701469013846416945871472393277143629445508011068576951400335290246847148144548507053563395404543785133436562004564511418398269265928962207980175029445284463285319296133383406102855680278269924227976854427909952451585470219859512634899688589044907284066343387672473200026523957236640891169751155998802071233165534046915999202872465056733811337524761310710615080027241879981629462684547864148299400148941359882743194013467691986721200152045295007313051575380727199478109664941166453517219300077049884225158928442555911020511516439789643986766013092417303155349490508367529451455020278306228591502300230517786153932140938077328277627540515569634408098185292043231247260640353996566207148702542756746424616922356913335990676117195409553255164244073857213731621294602482301390773216028114642320963028870653525850529496721178432816598102165095716970083317800159147775074905739284814222813925506942923037152328442079574864269838247635474009183847190125673682957705205834924607160700933250525913797129253981055085779603302763007975320639308787097760736618530091049646055205393684197151343039038719038086736587724388509139713610719932446971884777463481472470136056998979859631586143897818723087263464735115352433656079645752665929233670799836728975988916923825062631883893517968637678999148931919081564881580528033916415858451891774873186897313431021226753209392051936055260729711142487093115993431945608969560771518133606737986517078383259009656727871136210220122823543095313616682426042011827704098397949221877672041736126022787403195721170182119066988718268800350577373065615902018402011434531756015731616485611263938454676287066904427372935112953505114891030900000224133756684212005089688189599909567846288867906646444548615161784489954691498593100518542779630140847498601370532158223186998303406892732758244601687255264798939548232796585842799624851283455680868737528775706279517368472742316216911507009012210463511869883589108562026178506372400809554027770020222296271728598003344132052400389166257691384645437229521500496388507083120236674121717165934050614683316325392261930858866585663122008154959308720043305457804170690427559082823435249686805646120663687806172305561568709492873675901206094299442494239244747740444939790066232765429253357667641721243124305689380087351357846668978929391414056694545006513102351171043696255676775602097352118711172446844556362393829519383870589498024337259679416614472065953922722667327028800781785051239728239940915800325663285174185938915101613724359881466530103294851440259500558799891463801759807616150420150523557602998008534317702283411690057159144776582997183152355935800039097218442805111642321340151776520155666804733176513935307609259781566497611336505335547643837016643409632688395496303158385394327964045851049778438912966533533024343266976970620364885213528181381461122466353155039504011639269964343528413488166390152395831049478429457870738028332076722132666322902879757804769494060011376573)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11304812623905129767061876957879357759996636361775438796391,26286993318060046896767403043165997,2177945402042579981707936028535229224818656,337644682622688423272246417401647568865,7871352089657192026737547452225439299720834368319285991394,279013757420510034339578529760379117941766221422100231024298158736736831150758581320325097,1878273505521935811775498601638318267938656011993492915543813979389684934886966907047015192559,281815159004974887521045105129060308977,5538283257752544971953128640100283150619886300306370265737659026991249170432543394149427993206501412347603420078628706303]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1135511938489186197103767417864552158620257595892116842382503452335517645539008968798098815027181098008259683455752281689281773057960525291721822746019696324136790838256127518762400276828801733453596775083220114279975390593632457062327999538011133618168012948611939403919130993730483188585015934947817850305757739067186682489580294018849134058135874921594390839916675913379099027195564073966508682434222826396848761359392486817890055020568855264895186577643439235367691970801572506683642539654176452770884410729449904400969267119131859078788231200037032718393664188600637144271274258824136516173747717549337329388425614772613534071824765504616201474209542288310181229896101049387313870992780617706253734490999792778917071226428403395675478769115777961012819911091232422678219287574963248648673232104008349481275962864360280716141641841934652919712895125205471701040452833123999154647439271890265754006825146755692361321045285034199195215860476845068255803905257190341882766004914971473504044264807724011314588988923617122844420720912411235679454387184694166916293590383974551452551083376411387266830523215973285121049161135736808021074018309866033361030242174461875226523731772344340485466008131567244596245300417245256859920960902264326366806316975870588993360109387790862771013455800990350585548336144778633452910690003104438147180829624192411071723677737139110968655782861745003905558938229787587929634948979526808135367433440469479889989724874633424310294154171344727661218011449931839450127850839138136306522890408341094386901959809650047407843685663969916453595319540914470674750974001711796018333720987928074089902096416878925846609142096904275570469862291732301426916031307188223777393554026803883541079719566545548372871401182329094057866174339843096597345119354757861801018383394797265785651019107985863432093501174718446794976496096014153070735823405527615278104446972674284000893633103998062996922077609286309908420365186184149850534544144610795129184070213047048058289698374425304568938973733058240235424167514555904617502737777322458627330349025647315717353068686955802413871596702578602836242881422133002695822871059698973527504928510073329152870912589543057294181103668550262862041184262280479073448124560422759007952827148362027392594802232368474521793777397237757523451768670422172965787477132936443347404647806944610331462347509118253649729321623659194031472644730705195891696208169971688835544437124707728360794863256232599315117506804255178202691768355332508980939617062951721894523108853165927503295205372289433881766005059995858181001330174146340937485965298271360923760394544214702123897291206684966233126357265479107564246116133736782530412310608704925964532824024999898344179144441042498690763985649373578696523071824845478318633037331446953036297)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1032591779732478684440054691601686627791968369004825117402184987023881683400201220991023266162744606103555,150108559209487970577498798336495887405225995520753722425873970966996284900887386275623452833640912900,37403932655677493932873854142027781,16554934467505795840930580674295222367384131186366125601748887905468339084407344187316501379586054,15386816557236001712102816077008905703508437076779533072362003883941256665695282092534904205613086,1878273505521920975009660350566726643521626975448868664032775521364862765926636045622032472128,212690516010925636151815924593944467529,1595471651057511637145781069908116348316134054427727946,27422996422752135257797150006941787,13350953913623580747805653503968588530221104256214644131210181017317883037441415672050579367532636,265862475865004574750264601492279761047,329668097554835392978500526735466338476,2341268975356205881830385299460412090521773,2020867018694125737162338008442049429485606534562319517581863838779413875469413517023326804203,227315350220280950139801021908056217847,30506011848043777960028193713592598,1764090259550600431028786122832968908118491,40242806535669791468611287131789788,25962752021863252519119547878775262,180781498273245108719594865625443506655,2069001871613459173593639282693170227157472,343611846874858987872655140025574595043,15386816557235698170064884544621103250953470050250694499352808883895254383451271482134018759170537,16020945858162050414479072649838427582560552488320905080288784959956465761357451437754410433550826,21905774902142890748511584419682795,32454083870705731396463146419362285,25962722369331634455210688206871022,186104251976621769614739494942930115056,1032591779732499055796953553804809829935680703882030364052891259062467328046213160474054895392192299375098,1878358050654428562517428316246578115215438846089761182375626136681161190769133319839466428927]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4625099980853294422565931104509300635439613255513662081694060450100045707872265413565198715653122389799565151406690831651767020441807634056482374324589442257239983892798679514005037952305349289781400872864027184812765686113587500371720662236311236781787100905820530788951825917319402444252553648588384606269655012911087497440077412875761709118464845770316845677335907881303454842490797851131841950135351286109609088654582199440809976309572533556795631503867810344650613515128422682002843978146959591195639622492883915630145150415287609097858439921771853509459299106962707480111212777761314912228584270919456023994069028236306982603202256321584727749125163794681652583231334058004393391920543625055015841262658661329211337302434590453324587181268639291780177955457954733701814287531449327694340134617295558174029365446242089160759294341661424439780577302428951287083192135691798955684956315225654666370337066943854879720471753415407693641743777122805514808759630885788760120971608813975236053404007298382910668529743410280362273813052991599847075963431767235560084024470809455409802090005977149151292798224188531462029325085002606111136395418526121372160501317839201308589549319286249855199334058227608740617737895646455240127366907551293689945260484069474682334287895363583735243385396435645843545650658745364179809522608442257721285989309171972474708951433197333202373185388133344422676319082013793297200985945011456789238728454927494447766652338995795873702524405277146300553116347452738505916035452725600571794899208786040314879051893900472074058200095659329306679260923484323115144300195712325146019191658357526739719377511819643501655377558955281921806577841028775992946570179125404551346958859470517252258246028440643852843246216043438552139888548280319432021488351516865969096569517275519187735983371067755169446001426461246773531171939524208214681759863229750274509811086271973755802194798790737109411885292392758878415024865492931345805788944221337970455206078703209357259360678854521448262472561080228443199609461513321956342538978038885755954753686788443159373361259371618537454558267870957610187689101511648481058784114524448005245503306888002185032895056166986299203058757863775292818415819569161725735587062066648582967819692033915341557222342858281950997572638526161394535368143840231789575569702556718313667031185356535687372525479190045624816155989314750904416467015510517105547716589622560473244280992315272382990834917488688152409629582013683930297874248851394815924579491373529109798430726135282203693689891832655728742901330835278076431521319820000573076168589945430860504888486529998212681866693231175519647854044490443430592063484078186918692163397574921501901144021296914008376053780077640561661493623716040249960367718901754640827591331511916110744050670170180753839328601341581834592171988340095798256063682584678149516104943271341034825371069435903000978597509663552560432525480247545712421355486166912599580)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [212690516010915964745403122748622674478,265863855375867962913309200400767261242,25962742118342052648240021454494346,252655625905636253419665011148310599601415715470167762096727749865898283310762762399685260,38944762012251852897356972601285261,22717893406630182542727815610243746,186104251986525289929022537142123076326,568964344695344838688612089107159860164130576489550567800425107974312897063960423597128862390416948632295,16815589504900396403865275542078612630493305579,35569520287437729045229,73348596419514594499311,568963797081648130125786848845408986674288568077453739930732773899494889530901928398341434626210703448816,4660951428153585317336566572445591131455870668310179812989766425495286105305797403937134031621678471095360241,4660951428153585317342534815532925863485936052687049192480766894756136600191243206374678771630382347578350322,4660951428153585317342534815577390025753065471729700450724103051371792274302849182965830483889420989360085747,69453588567981377546912962813030125216238315756397054057509206201823757299334219181380996335621217012,4660951428153585317339053552922521519257977795992672704843399858316210840280765935127578367410333255731354357,4660951428153585317342534815429168007910282843476716762404995554752793525004440880125158785524764474320460534,492563259969041626329061417460294267821742944036884233499488375879677173650456211904387972259566890286873206577011447,568964344695332614979630698385549169469007930301456244927100700436627710903189857069787937720370888547064,4660955911744164781918605965461036520400947575345283497310625844010563136280817933302284369074014407601789689,563979396199995419810574585628882651112539277053361566564956708563901135152363819267281604469938207650875087152847610,563979396200002139591613800237267304532506539165601272839740770235808944226109362245383394752618331089233196229958396,568964344695332614979934321930256016561390529058230443102735475919025216521777515716507571499372151675645,4559597732152700545579697946860052671864760792368080814642634094309529748776227064106927642113826340711483909744005061376,152022403593677582041958165382393793977935998754601446245486638044470133798375101434459788956173900546,16020945858162050414479072649824947609226977168423571572745275144619647189146181151513858628426499,38944762012252443229207136328719108,1034939117892732818672565753535174235378908540301292554415461491186137466320018386701488265994,5618723658711784146805758544751913010945304183958192021077084221015654749994072085341743119045132873136366070123452275467,1955681867451422169736214828711228874971505008742980855984895880247657096647851970822285335310,5546274849882225553863759469330,4660951425692861477918860893586614768410783332944420402734601813230681176882851389881080197277598035981998867,37352224621794922869388885580410536809154135006226135791310376017819135414403710888754036326404166398458135847535086978308884,68845141137694753161213797787904653979236604692018430184794999284707893173549779947975304972279735670022625925909,568963797382029457683414894474234114195060553306524532689140005625357411321464900132604898528275093101334,16020945858162172009143295409101197221843564411985949356691971079422446302388036220914966863846167,159524723336574566287133852779850537757,22717804237470505995342924239608606,16955440186377570170211019391865251072871973678345754648018032892559886039565656487669248448830239,84329853008180943785233399626847873786730021196664536899430102496428069382986469458450388738145809748071027612448,16554942617142278038833872965157300192137954980907419498847831969103008533325696940434485488163623,30506011848044368562052540487342888,37159741618167118958475365855632174,1959755939404091146432101196552525280438634306283245582489128832327891442223151943872408230706,8544983082802807953714141098225289416477810081831521460146598347102633042370888129574149078948663,69453588510943374530801926087136875571433219289508176440339869343362932410554845396591258303543221049,281815158925745516080961155106438650682,42269215117471162128203851665414971,1034939117892732841288208074850480467065809745965206170720991733935777804377651373647281822528,4753999269073784573876480514881,38944762041267400769710189517478722,30506001937269170889504483959413571,272548555362027716455003019535537641547522300510616285006529861318898445482909359839943492,3179183572912907672899575454547,26043871829302538359198280382487381,47371563053654512606038,239227898507748814978257139594733225443422545829288102313457314368718668776502810087562073,14767377035492873224244865612651357,212690516020836410021160769756261555038,27099309798652244937229145442032479,69453588510943374530898273249001340544136041270392826429692165512873181409220580981273142353731885921,25962742190887637160160638316092260,25962722379003040868005932969007980,170161630189491100454472846076567362427,2020867018694125737162338008442049429412034775979343837623957256890049422865217017759121841020,47375868976516587854718,1747832476234035840297791082773522449275775,1747832481102477681035248948348208688503681,37930559327922571189124,200934009304173527545696726398010482478395877910701198512448237314686925989540647364500357,343615416985061271416071563395457948550,310727142806975237542124424,47375868976515513850762,227315350279702071877889293716518902667,116927892587787329545843521772612853030165166889876,353584464723875827563219733036420635544,2069755882126168233665907886414780523084516687493664236614038757316598993654021049843526179737,2902094853357657266989951594485163613297562,45110396656728470197317215730113436,3169277632975053034082530237341,3169281252668854067275066940318,246687868492935270649699463921148611988768660975092745522292594262203646033604479019686815,3644649027684030463883810872224,2020866023865453593863596273717678511619044779919256751926466447091253017874981028722499165089,1959755939404105985007411819240674102191524087112072824147776504295996061615302224829534215074,3723874771756449818464516479907,29856974723800044570442618154556324,2069001871613459173593639282677774916885413,10073614885225642625559946490693943748447270865026769388523633224976380520035152991057949784409023465093110695,265862475855098636584342330034737355688,84415795537784845691319311970782190505,8478229413858387590125288743298846195398944018374726815394151051822129757472716118427033244834730,153389435296661492785401079928677840483537694937678500484333269008488415808155454174075142903110835116,14318232739661051417947862645639503644707298221,3564773477729068681472044737206259035947620827148436283215355509540932333056334766,16876708003264511321536722106850223,246687747053895616156606085701585809179406826088572939618643779485319909312417218117278640,3308820447454354195224820376135128793169742576985450065820123665107285260665708624848422835718726880728250061565231995828,1317143285667613187598888641217491863435376766791982005,980554908393378670689491459000,40242806535669791468540917581388729,1023782637246374174374468139226923248000974142375566268,136925250427841938644420574668698065854,30181453675467800454776167274781631,2285680700910427691446339945548588417883943404082692539303385653006829010392850180050743237569,343917014549389605356513497589320538193935879358336425140607401586178378711582167678847788979163491093622091308201022823505959886,4660951428153585317339053552878057356990848376950021446600063701700555166169159958536426655151294613949619151,247185070290283686591309534004914941321069781144913891379717976791258647284221590547241936,16020937708524718350805763679478875659432874319519736377143076687585478632130376360038280922438609,8478229413857051953358979430692031166169105776378760827245243320458990773406292433961778862463955,117297638436786294626685437540822718055559859379156,1075146929833856964442831827195790341152075844192589173298229114117353760418830152844711825933783169539030,3228691499240032483407235750873,30506011845625926320794541882088410,253152949127201124971917484538336235802459664124740580649503699897266388111623877003353052,186104251986525289929022521747618110429,1629755116409128509250748268121914822231424677094134162716048223050109108232096855942060579807,47375057994317358603232,11196291815866810011968004041531986138970037217,1664378537034692266002733321218156656981604348470565861,41216362206317806371462094016388070,126335341702677311637735310232993209628130894369964034574426172005586075703015117637327849,463028891554470040796126692058629976213332001184501965512882563026353201932607409980662746129070156023882601292667903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 542325948589222313524124933151482844383541960252505394207945916968183030778172803500323281325011468441068705807475852411118400119608687058836281204827324656374337828105179107249007903031443408044975009266948878248350106963610103397182471947804637090085066878498868499509677679295016073016174060058212297893985445433579545646604777080529473319101715996316269796459135338583110439498761728323684150977033258969918808301780108146371533042850146462261622178297076560343083331284523130478601600873010720411748887801762312090227708853552079570874974885246591988118886700414407778510000901641154049533675707114875077867397532555842018385071469979909212924782796799162664340103356016064028074997804844151644083353050412508783827974651221137790935058267501476472333534886563245232513944267385453571232910273939997905901912224269874706270521240869591616609939010134570670885197639207097618942295445485811623315451058807543307014636317718829191984640742971937178378774331286411373469302562852762561919174757995421532388888987093964287250207464245981152621846712235881887563867111468882946529678158773013117037125109270524198920572661794416186633295244525990941145722899261415855598527455105424879268603363559925030910131042564137501277551841798109864865029671424251329170442693129829281391022521285092165206932194184910072947646833836671584883018453703327880928504222923564708201169431894183195754318173594534772127752275031751961675206601632721795469107278051793577748772354507143121464753643780288500753411538542891452122882304562804154808643600857297028800396746869789745453505089469716124082239343127021177778805035996752328365708215482642129307713867970501329884626011484551938622952549178591539472978567857947781543526306181281440885201050601452898802363692034046124584077725678004617846151348333998474599437634499880256371934392244509138766358793667978468724005388606044657737969475177427924884342345798300121733307464905855580636976607016919833612502377780437711833799761960221731927792592406799181470887356512234503718100026032172101398103281788755833651429042056380192465819871083447604652193815302249426611507230856529695868939647298754494172967360101103739653864763676390849589221188274355816754988009229243335005131860070664122627439461611767138561732597705092695274060949449958074739411039652143094599477852654220938858601684178749884238504973752418544804111744566971122365608435992587076348109317067047224499056454576876977564421813668861793611263666581111345306799231277397022194741311081256141177091141781680212496336647311039757635349947085150360878704395589316220043634022894551967175416570014504538421249961750744303928836310455197040061925238352747246167912509177531412866953922974735127696876452356558081732763115156579899393446738609335864383862859792846768353358113853959267154674859870707781860409149788633049532299633264197287353156004010018026174796404014481242619313347144271193588006265419149542770323060234841370480348825093291191640232677884784129706604254618442090685128412923954646429273678046996741774319200349915964556607112300772833061461427876338412387131550409502050969778443366555845206625125163686071655199077931679826563685326489141126765458927316175254355314811342218024128703614685783044326958320096700675290026568311234966980657392036733952406148655960868358586854619665963957096404591625034816815130995464406694715640022953649771760277584971514188402519345427749614687767732056546296983172485367996)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15421794621538114745079398738504285506066878409605554205038365357957629927907037846549,10073614885225475727121369046294867715110980730015168508604320594891030823739860267019461881046547857507392535,2177945404801116462586411520497713007827997,8478229413857051953346313676837581311529025507816607383324830270773527935958550741923544986393631,380176407275727795746611374063621244163412610817039392,30506011840789780536624645155888162,69453588502782796694636096728688437790650882100841584254245714747469147036217197703169848032220716068,244591987919674398055284643812219460649,186104251976621770942905068250017831982,568963797548940112507260119173206105748881928585859091631727899104627042353740926851378397456443935661104,38182514099434170919621153360624298196010741424950887078021485319363293637814036834216837480443554019571350477873,106265644211640581674403900863913020803055676171799866053336117,1955681867451422169736214923074334424316919896404550255390287194859579938923368151506244901952,29856964820279729837040461594139747,16020937708524718350812096280282325998340575976367296282655348502341965803720871026647111207525477,8478225339785099284374141139946204492772703404880186497422657158885508527705365311155036032703811,11539956788151975865439615478289583852442035311143104173801832763165044042659312017600089941382610789137670335310389308333345530359946566,25963197755239946611986586878254410,244591987919674398055266631612733234508,5877887139399834095167569058277644270212371261613808637725921553685842,26611640619901001400292555427683668,18323798731626827886820770235890709305522993259653454868620561866758961370488369785561796641070421,921583801359314651065495956518384289653549538930597951556893973847,218010673040912707910636591971207224664,29856964820278696837386727805328730,27748455844689161159221699807059294,343615579333458902830439810956124036449,285804384990262908855224656473099804005,38182514099434170919670047696190411557194647322118345934014514325505621236700314805114336367523254332081005763942,41945241321511058780127383565475177,252563705030939839641123597313348869482,54642514125023139691639922715373495692567398758354030101110123,1955681867451437012834874927867146354984078529282255673114366918782493298776227426836427873645,85178064450114499509827381686190224109552315240145301561154926,231768049961600206094532140278690508113929662190863187550129612896928365129162454628867441,14185323849530064705952744273157081852125909942018518731025526375417554902578166259509031288184180,184168653947468969907482902356989914389424039927158,354259625654010887994886139119634029943,2177973983284185192088931761632634967268728,12775265998951518836801695870511915566751999804931871939961,204715715834672573900997509266607873402,3723877190198438901274415635835,40242766921589124326005875112582525,3248500954916242623680628399487,30506011840787566422932642013617537,14987886706212224970567090450530900485863644548,15265432253485844226364125214017118235192767487283635906018743538838873738959960562012161779167358665752508426905357973015264582655122821,2674044787859239593324167929222,40891843652660117640569063149837707,30505942512520064722319259318623629,354246563187936337726579473214343552399,186104251956814728986173395150039129489,37484250253796350409202520289418642,10055266896297555155013064183749415081843732772155549664370471305105051545463555788245911940672063079167663507,69453588567986350900782776674585967360220155097596178528155287761060270185085352132380333076874632596,38944762031595994302880543442181525,1862167349004541543545250133639974347382166,8478221253777267206093351883146653334438196435316575767251537124647295378708971635828172687252888,568963797081648124157179362858701035771028685079549657563682777698215459718955208991140842029244617956764,8478221258750621305664955612879476199960889540537013054387287842438114142438532826306156408446365,16020945858162050518230594189232779525595612989072266932089270595969190464018847737113144025980318,25963197796344310138772298990525855,4536101270715826118770638822816,61846091115797093430004476394898834823089169921600185867659904880554745249,568963797815975158644947618602205246337863654176633625346236210817727425973971173631624040516901929065890,8478221253777267495118550238505775223689332507376681985549253834909411741130187668637236139761059,26611551472500956390102677898501542,2971917980834009760903361293961776947738878505660356595333332679420417109299862951,2971917980834009760903361637249760125876252791496668357254118778352889420441230761,4912451969686253841373817511338,4753995645838190659735422770603,1366734840804053956537292051786639048023468,25962742176372263093370275501612461,13350953913623580747782129812454726223719830954755147060969867046228369677442615467796528452378030,25962742176372263093368073793346991,2003795266946496588842850656000175609650608,265863855058951685193079063626908179889,14274121330313343125339654678985121838117854642,203160146926385617152494324943089574885360097369525,3772272901642339303671083942341827766820680639669264173974063500083112661371100599,5120215518397971807012783365560,22124517204281469781004442167215627727972867513,5124762871107304176038280581084651594262878410749234161186551885526836132367538322543783288332180025582892174657485643194,265862475864986437616253342092771204540,4991683760158784831758849023421,76360514105272211387500396478858066377208970210190366622429776102387303691983572167449575662974232186229595676094,397747368002151592428150208,1137859782614925112916348713518459837972079396519394120236291828677358104354145955005381256507198552513985,625562165903623278522980759732824721978631505115018969401014932871632545170718027954092167051316042341165347461242306,25962752094399687247799226938990021,135893665622060774387463739077377862046582568043620302282820619126391208856558617593414738391226392012,72151889094243864628509955381298313096602001412509208402088899750769967773430455590224067930718570070172774800845,153391671420324869782443779510623870251559926221582628976492639994896704287693562980282965386682965457,29856964820279730287382827313307091,14318461409410973162350264984965399331638517213,153391671420324869782443779510623829805056902856479711062337025358260660516704421241414583256638561762,2024973416657161337324210473385110353204725988051678082080707120173791689899049293031496523249,84332219898752645305340547182776070107611185340660943517107360117390611815336594032350652424361717074522230234611,30506011840787714231105397662064116,3238212052350250152091652984267787902957749785693335032667217921191727275200526877190605126014005721699397711953451064831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3274732903349833468328651101554965524296553286111333009181940151736696779189186366081200143249097307494031544173487644159294127221611271450858269110549388459954967291798476769463564670809472416779462892792444469290582197150089625133952810193047162119609515880381390814915881973721957461161985946428749790478048457913918265434089675564959079593882017304323141048721496721020780641040208457898459056358512009957412928610300897195265005949695498389500201756143488004129461358327257280631120129365966910693374067421361135992518944858484777355405326035929496157232444012570899109462799829684235460107367584155730952768797581175115853310192129654298636877384878959363123095789206297566899451522128244456388303168605424378987585912276969982843062002974064463190253255850879273287615029433607849168709983596950900998545183326843060840007021388654293010352989074338534965673823277025725757493812414947470653548615526642252788546249831649518933599133256101779456855535523354905900976864903478588849110023163961206726566102558071473402057709112321944110628307983337908567040514029470224022235763373469533432412772351634766045092567830495923498643440184768070635529473963173810269029042504916747981541338524504310293177126126715201052733799062034281979661212047131920951870739281827675657291321873574747961379962052192013157068757981150057273964488835899833444588140918909149180725411726315336133205000939184375214253124227128683933004680339060962461039221684182220377156534204990126821877223291600255791012288435373564180803981110212479628807560387236468026383723904297717097680606686910576707897896286475962121839789099313750012703876874870601378439243783168065847721918097978334041656479791461423612534789863116506630924535024816400532313420806489085329915242249999828158083371307193194104414646794252971604856493508121913562479098871871820518617390339337770965629632362734059685992774418132742170099980714933725654294514499207484380924324173401719491093813732344237491679096615056090630201068506980951307260325955637276476908302088103932192062752295113954207297933625110475775737201081101795901325210351362225566035082607747268341112181096358383221917192484975610528635557759296882224824927305056689743892264426510697916267615102453525978185564796392187764153663271358444840819784903473704056008437740949515322981714628518158682233381575093141357469773797542135780713139009286602497316632363854164161251109951721225398846336181772590315546661245790316674648403724182156512189250269820635191920437674321650099350708015705252981181665775017347896051708423198387373542621851576666972302222206560944508684244672162826782183225091315965068782751201732811913692875694933288373838284471193692114686983237581016075465123928129494107767605420062455652917106577407330461025216294859304697388370918319137545524589419364507670496501630198681875452409710302238909948535799299048303746857863559311049401131654248287167184215644206258547541885086718417648407659437404152127376578411774678387161647820507757359959869662314229681415586824695046597617813694926460975207580911792552675521500855730097829222008648107624390442511956170109685816941216248621469800471180850965206204064908621307172929883208467039174965304629782293665545943483330070172)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [9927157977355489126722631092307036489108091192097543938977229882272378467932546685099205331617356203887697436,877157780488672334828135834133506958712728154549912537324553838109,30506011840787271275027462660726312,131519164172494750538718757239447656598030039840558921269655067117001921788260684941190689987613957682,568963797382029457683414894461568360340610698666444264126986561704944361636002062684863206490041217031843,70273907754914997984717938148335087367163116140345388357835457409631940069329962704369717101776182948,10293940816079268550577175181194987276498657991405880557930191580692645484956895419851034816240539513305996970,18912295173486241976907161771439124674040307371,26044416555555656003795783109582510,21905774932366479032794878293679791,10714344916158707364825774562375208000260053907595516565093655366784148733306120278958789193998031,1595471651815824086181754016966977393485680878293196496,69453588567981377546964819575500405422736774997522461804537870119873747607285009087750252812895887058,1110982845708758872300775971889689737138785146049379564986641995379063241173225029795250131933127126392531,117291216067222273152038485478173014434154536148722,379794836347354067361381230725936388648349593084188580074456917575304060458143138772301416150661167103515011707059289835956182780,5890273409659585289945220297641953169029658500185046938554093003682764009113767417697764134954212753074659111,719027515827586094963409065585675696119153403039987637963256960557691023732631397637820210734780047794045,26044981025994115364850001570602903,23773754164970606997842504385264368593437728667,72303425141519341672639713924085424149333818080554392082000054603287837332897709403042197807221931083799935950787,370991059318468851910298184435951006197285023116073647210253212582062704725705630002344646485942414803964508162331570785124917191,3238212052350250152091927225006840189418915836410059524223061423871422437336943043343894637372008916609224548815769214955,8017433857466941796832610183628525894125442617536145528024348545629386908046876118499312382472144524965392203372132776803353333528733060224405053439]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11946327600872755991934826754465933850639599436557956582697850925790360469271793972254295749223114621016520381897485749308177843264850414233977771468352468242254918427351256608333932162783663102137753992705950339388512879374657327452172434500348074170200935214885362148641340537693114366414633204487324447325778792629082101825256586023093127996795275409447468592552823074760329142489328681068204327324749080160370731209044532810354899109049193608568144467965204530247218147460808555893431849810417509966632195358097642036516619795388692668302006429419338592629960665510674304287263766265373748846203079363218894065141377136049294940119108781400775234570347708156344468105331060361134131501938580602660012596638600941554005580361358541926858174037524935890613813532382944611173255650170858503863437285584983643101773652526327240050582803352081245782879272765705970311164524430585133519812919845471172784727883716271066477628316162656178874994653100114262075574906300743191765599962312913862062086833488434875093881142123443372729163987366591979467106322878057964725350372444492728522794574895502393423722810058781191832776378888880877795248000704712685928307880609837392819509313131791261462330213676174955474350193169784407419388497024562172546969741425787262591265495837037128637926788580879343358962245795562628401037945517401073851010976357396938037886829988526900778708536406270930164348824563907845185948759901316672083726769827685535201692668277352266962512613584394669370249925731971194972715678978843135902745589207188180430493870582707534402630541494024661640733370484678987221453861230598254903676059203172344462734600561656381356026769452485698424233964037663471960331628282553106321279209083272996542985443860063110429213523396004922759653819021634753503452498074986357837864413900305676573657489219148841890816938792342380519174466080470762935521216415794821513144783442803110107866011014036287115558373938617652468265952829502916060718299280835003066863156722015544318014813456568893489412558647279343197754217760536023303211706787295407706704466584074098682156851196757499352386940197883667206243565959300148429822445404950430559798393536093311460684518845211158716499323731672663721816077683627850141558971104535737833386585967909732182962365689983971390417874915919774774433180125899782064398191851767978767013815856616728846033938932602765995574329902203269514529715474378472912266998803193042732541968905548295141105677462439199696170100511865727761952210587574974922713346825961091902317672438184393964294209623319568853734226971334823365407485593737301933598136139826297998201716293264064838610217179000978012708223462925340537153481569680815214324353498501786641107827474795125753580063048356771366858593476844437243996520037838553854452368762498961905725753122864296076612446674413906759393161148331216951891723014189966420576567952)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [14317759063947192393405925795826226466360041499,7871136578817914366800820766959399469535894042120185553229,117293624694682433612928560141465800107523313869218,719027515827586094963773501278454419043761591879050555030436479530603487500375910118144646632242390606328,23079791476606755443728908179912289838908855922878657155767356768968481554496591946448655932486370817484976355056049262405062036323148287]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7852142400091371954235895622226137277444939569443509398406280161312050161625098239526828732502730692876306847570766981221769626240849052096365716681175353259445158809829513854094420174920093790048929785501412712847349446245214005508644877635214652570828702380842386892348119802662142286186496004579577147281838578672303711638986624095512620716567187792167227350905195556034949325857327678617981544811260028055001528111854370055123633190839273540677075867773587606244916453063630887772026078597191956071564725336932163640009620483213214176522358846848309545472413211497990860934407803216738984326752351386832427793049413420027338526877716293663409708692090798766315723850711933740431674562489186666871704880921715077297723935919956254548314213915615245160433345262018243221225038435181286222936869084562716597855160618571710094656163132420359581950707314801999263602398308538654787429005265998844152879513625983090187943951254601600696126251321638140312409474590657615964196773283404611789057461273114796915126547840339200490215788212911598486078386234662495532257414546145072037808967004768688026006685776934659320031348092773353542303820724750488294933791050114676452045772124448489423560798150503114650313838035087501704543488969880674102707405851748237111447297377445280975509105692555497399144126326510461929953515456797160248450069610690651724483651410387147794953610939448934310364878269103224289756786734469627486880255498678350245139352262974793591324126099779177691059788013821821791140724495743645817567821879795501999408594618981350731110535794588855907459125066503653610726663770652598102369197820102632240359516181989736166110638819162987677059631805514476159271012794622784934398018160315117212240968490586408796760104979421012750867723428969434377430133498005900100953782929995537570052581519307537863812211660475973158399088478022557891337051018313626855921189317409153486145193313138193645478658660065782828408068541135204856422276484255552371755718197836728948198460657860756446754969810568143766042901293669768919043092295099668609687114149340675345739367558258857100788695596355627974726440029342720137141088706885285005067727294337434148721590868665648664180090547858130973151098418341415498470181910608218838678901999337202117607735513984928313513261512852808762981551340734308564322366162267833807891126357867316655192882804625825735449044074674369295645685839297950181049765604470304272246184997410674482516923291810594292796967458466695534675976367993846187747413303176259606019532601218670700357522243231742907694231235445638559914668111703637334574361179980115570159137501407601495249455610094588477538231711844401995844877771982473942974260876686852904652159846778292716450565974743718872719125251060)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [42269215117471162128214846781694606,10714344916158707364825774562375208000260053907595516208281732190294178468734627916585005098312466,2177945402286038221594547377742601469305619,2506665362241517185323719209036379768906756007349931198302961911736397956807620653722641232552321693017356510012593292393996164899604,84327963165321367799433839160683765434024325540560324867847736129881401151023372607750991538449946888259246334777,10073764948944221665089687384939092471425372318610716505056173090827573070896659242289392922707498634892649311,10294171509787712933675556227076384953209213363154925868752624761085467420520712691267676900367771362342511473,1113240908775921864777781481017262825513491633312415937680305916193445976426001779373611030037931455783840,87771913553172130732667574746019098309256596654596953093148460845071766199891861727152120087185564583,186104251956814728986173456724032463855,5890273409659585289927813437962341923223165987601741796511672754433635486258116597663296669323430335879422973,38676475173449258858083529626365959854946203505196781595979485662915095774341098359643207682384282727972054171283519680848895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 491112671728665463485671198176086880473609169548221249317554076254645405116675360173493777441192645549877728879099330516063230512482673005336940560367615831299788536395034865923590248971134137348056120785172492819865992326894204062605572328857559348070902737530184459555504563781471894736896154426986644074369456037199342408329507834706968771118755325937625895210741698192979737432519258311193770902279540912644617877099858188268240292347947749460904697232472598863964135753538354854159507024863197673932792241156348373010574017083926694947325314855295852011613384074619308303989891259987847495273849904973525715471248270086416627916105809234418106887446968565770412829929863003037095022124382839787092956995790106582020219632229768278730106702106088194263650090367259304153096817735768003690568642918226576506228574919350068596998596051288488427442409980788231204415365007920894091628255927642561346838415191092686747276795836406614154774397277977796799767835223294241183698269790116902677292252793408077314845064188159170443488666279632595273518717167429202769974984241849767256137315228161668050627744502988494090325541279754252085154334249169535523841772028775507845690928232849867824126614855345754206964336453728240230547564249445636948516649689467608773098895517518637569429620298276876928783706438629057105729414371927447907018804249831073955082878860908920186018120247689892818909057410402934568041693778709669815612595917321921785274278207293973109829605399540740030507435298540987672785458321213636735785532414950446250064594249195463512912057843333365593683612903522438466073707506104505766961435150464797757694763155228950841478674696862756719739867648084625261873257890589930843959390935454040967185052534181803049161459606317400877865966132586867190973026639939566855890084971355056747566102032581010442741851878904843185144632071048488807897668030324098982593182995261381413852913871948247252358729192531732993902105467294390178674805574347831216106028787666033927134317230226089155235519460951382142125690296431289676248335666043468885831355053438052987907157709996157740833615528533435679906946504838015955251481121146295475122488926928700725060067721259413162010381400327280128309325659621060009616445139859091643557980291943036100094523481477399363059368006608471526611037737507280256525218073017401934420578286333795295208361855875114878447535135626056673350504157557260954011776009592480381742901063917053738939669533668906836459804623277619127717992438293846692777709311041644609211555362938754122037032959536597870689001992416694573214687365288100526216825731761412862525202985763114416308646256744972450093967381903193594371900838775768774630331294653390557294459853310294227255527849050399694383951204937537284354684457120662595784664794023487435465774735897901463359378881852448477572436)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1307903432148279707620333808883692382844244861767030710905229580800609898686095991366467298675,736946020677911906374328572157560949718421412793393472580284788854460639450936569848543078449241557607805,1034939616672985752487077775872339415621667896103493658624551879659169018198814847671140984190,4536115777825301100790985237887,736945473765065566650945193512089023736558723222604184938261893440805269876145638614320261080957631702477,736945473765008528648232854247515574544923966125394244032336043066447470742166332497955804521165792323053,3258404480100682280717522740721,218673016092349829797986224038379496949,9808956285658711183941222785671913178990752797411680462332,4435293025588480110489119932498500737065846765223433223736191428601343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12442715265641438683497884794432189952723193604851335499317476540869210454435056618143990321130476210819778244466558274626203914935215954987932424907585991430010184060288677678341138388164084897722625130360887322115687284176967739680384301368229943167651855315865675897625592515651381419331254741255467239555771315233805604943162705687923545016024297120055360276825290975202955570771575968052252150181012547221647328232636007822583001432224018849503262559244748547668077752793704612339986696860382250575669296570270805737033841430868567950190691729078927856991368447457651603871802575475337422050658786933475002277394386315124040625744896861418117120889351508195428840012729129542913620917534130789126184800323042473936054304941545747629050063032419743053639027531671179491390130628676352434310467354985642736465938392217652746603476274936398945708537810028346432894495536223181797305914606352865764630715085334209502327777811923464841737076928202181770294345170136599758550612383330534820579653194169761422073052566949305893622805046573467552674445514356694993626920671015631207920454561545425470491027452776121784645809282239630195273438172483555771783768967684353356675437722500430438989458927365697782836964271026716741912692852210430385863480135647295124227795146535901077304295014379016596171083427612891338299756341929335253233776431609834272876600476414853194793389188043608187282223318407774942264856477050413323085966133309794614465637833559208387766984290759298593348684754432963512127838810574849178603634981868891490692900806576757266623770711267005173681381942398616055928222915034566290706367023613569385924448909975258148949581849760895339830249807303447253055351533451619390913766282705058328476489655066299385551629034959363189039134116430047663156398801572412504025421630998091123448580914217317181103929127769199072796182650518588628595244422553408728941459603369392531420568890490584054672772260194238687366716013620509171605052722772543207774363540147128540201015078841127315610793442403893122414401725066118343325629695737893124932980250082316248717370511024617426594358013073106114554840307589753820581280897522216665952454526825542530103015972309888915491644589802316880210129398337910286002766190003169866859055812540196905280381439618955390710254529249325316898718505022718179028283205557495296888703968300327101039150872053838751182908467571751573616353754139921687627629239615786002437919514967704012352665917876607546177449281864187602986603696407412822806136549037329519639252089058420979244960258565085252735094164067039603690832932989150007550687924913644059351487375905866890732673883742826426122141631799683304917640357700853367513608812455982800253287423976375553131968920744870404518409580212444203515068538303370381825)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [568963797081648111225378722830232650675959440781489077446443165000772471872386718285346750212214051939913,116206172975350290071164881086034152300193406593868515793310306011901699049480769433487662048600401597,1340496007769631485000628939898242433421068356065685690915407827990279999482309378665401657024,4660951425692861327158302497425265874337473225442132244653376362974319196279992970803340464697811724572665539,5376637732640971327893625589613166388993245017652191668420237579227948157365314396606778479396273457017627390847184119492,30506001937268728167677502061061829,16054312505960861028048388266095886457234569410415161480477010623053260712659158752017624320190154,10544766659305177203909880124859981902607642170569716672206,69453588510943373377342278567103560444580346287752926891054904094751772516359227430641764227457590991,952000886440027192864720373714196753912216660418625373065032646363413308765777832625917094936119416989393,1034939117892732813243817368548175455864037650429034470010161847732831200019722301748560373686,2562385144975188253885523998611204151897006310290444445645184604828957176694242153667167946379440480113552446061694527415,29856945022911245697636044987869113,4660951425692861327158302497425265874337473225442131705146102308573549948175482215459798206709830187550353338,568963797081648111225378722830232650675961087090103967913342566964544671083591648614190542599999209973691,5070913132336810622109997770684,70273907754908035337961752596392092137194257299951826202163429984754649511021081721223998048005367741,70273907754918976570609216441472330425148290707066192007041836191371463781145107980345817368780449726,568963797682410783748648034897755799440237546912810945710348102736016968990703100568741579365868929918911,568963797682467820755985400508171315919513009501320386825370748951034780923285023245134952793642065045440,4660951425692861327158302497425265874337459738882963422722186126899303436741856711949012289992806102722521025,69453588510943375320011163554060206967001654808501972989724583801689768268760765745325442736802867138,625545331550389954319671926292982033500804587875963158692368696955300187585050500578426860649363766087223383622264771,69453588510943373377379332940285198793648665749604027401942230593516532697168760415786671490763696068,69453588510943373377342271328331136047539747984983066347317744749550247016948356006421157531594368965,8478221253777267480297162816129302209472246426264629780330695797707419544079616915624355545851846,69453588576129521452058211028104976371639705721389986884261479242964869412751709283474792011243038663,4660951425692861327158302497425265874337459738882963422722186126899303438071328294725624816198045518411179976,4660951425692861327158302497425265874337459738882963422722184665263845301094142564368719022092739552879945673,568963797081648111225378722830232650675959440781489077446443164973547888595588325419860744211293169362890,9321347339181466594270949113501776426999513188390742803283627029137335572360656509369482694874807983323326411,4660951425692861327158302497425265874337473225442132244653376362974319191627694985556135352256344782620698572,312791155337428336575126028770572517724753675943284311781998215757384655241753433035412816494794149337714028099774413,9321347339181199526631240429350830891333549643587623284076959622705164552760340879563297681248061380519634894,79967838809709166604508193661980772373961576884969361336498361692391864755558747755937718404370443820369950386127,9321351819491236721267872228466100743485495242192757143683975138174262322398375688757570072855800185486419920,312791155337428336575126028770572517724753675943284311781998215757384655241753433035412816494794149337714028099774417,38182514079275919992080814058907778042572470180925945550962469113323068517321919230113222574133612525979105863634,69453588510943372952316738626737384115717705173587473720763863010364861726950165732837289131258259411,625545331550389954319671926292981972792401705821929692459184108720334355009836780199066821530225961746464470959499220,568963797081648111225378722830232650675959440781489077446443165011659513771863071742365381939440214190037,568963797081648111225378722830232650675961087090103967913342566964540683318474655451965149483029363795926,568963797081648111225378722830232650675961087090103967913342566964543341855615676784755894571200600451031,69453588510943372952316738626737384115717705173587473720763863010364699487486422957729675814918793176,4660951425692861327158302497425265874337459738882963422722185761523894104016127161027804110922051188739385305,1193853401169280587600069052281607537622952767731241723717593414832856230189227371044797382788233855870938,4660951425692861477916374216510874800993394694827937999914781984104365860555078140817814534029904641330882523,568963797081648111225378722830232650675961087090104033771164106808388573764617862836276665908760454211548,568963797081648111225378722830232650675961087090103967913342566964540018542247202771567873008382077151197,568963797081648111225378722830232650675959440782028584720497565780913600457636554723347612476829568444382,4660951425692861327158302497425265874337473225442534028204298418251648155600060192872704812863960934871312351,568963797081648111225378722830232650675961087090103967913342566964540018542237299251253589966182884157408,79967838809709166604508193661980772373961576884969359930280462374049058905672496545355466141016439580574104004577,69453588510943372952316738626737384115717705173563528477937833496953012633885150475797277789302925282,8478221253777267206093351883146653334438196438309731120505226300803745099087835438540781040805859,8478221253777267206093351883146653334438196432322689663179182496382330368778996218789402031269860,568963797081648111225378722830232650675959440781832425291266732007039744273044321985619020752220221188069,4660951425692861327158302497425265874337459738884771228021976029323830008448026372296556500460745194819659750,100622011561272325788341195799293729459580232017520091842245352415548383905983492617764087084573894631,8807608129509460633406829959652988518515332160135170514557287648693442996409425088020144026850609504022800360,568963797081648111225378722830232650675959440781489077446443165000771807177259187412803616612894906623977,69453588510943372952316738626737384115717705173587473720763863010364212689842848879383722819217106922,625545331550389954319671926292979726470315665248380332258030189220232669584989247949387329113591238859305598442383339,69453588510943372952316738626737384115717705173521615899224019160480411330788577660695954092904785900,568963797081648111225378722830232650675959441183812177555131556924202081155131376588590468864382924335085,69453588510943372952316738626737384115717705173563528477937833496953012554650942151843246332474140654,74556796699002082770026141793591496762018745817802579775600581771704971471434309238074914808945171106893620422639,69453588510943372952316738626737384115717906138928707020671700068913576402970074655059326499809241072,568963797081648111225378722830232650675959441183812201500374382953715492355266568495318009340869667301361,312791155337428336575159476902796324758093068806468295743257877485771519941654598757817764725428485671014968275871730,655096535529137492824131122478946487287493237841669008068192844478995719616588901892216838619478975801117981129418739,9321351819491236652007653658075454585532802891403962962542602313338334682999037836417107639297806452943595508,5124762871107267457659149562518156373685696070187970295269042299105831937200922105746844199599348137604526996492686305269,8478221253777267309851207458799862545975756493476029420317278369884509277998053255976228715866102,72151889094243864628509955381237604693719947379042975217500664784937392559710076230184948792914229311260112037879,312791155337428336575126028770572517724753675943284306840663092109909617228105868482518452789526599295882529654024184,6752628889271852178293482094492174186355763287552201460723726990421639118838714472611083190715849269594662905,69453588510943372952316738626737384115717705173587477375543806955625901484284195317020121611626457082,45397291991281622432986998238623397140967532496670733970068843645534134381010951501490047535241919892601157298171,8807608129509460633406829898944585636461298693901985926322321816118229276030065048901006222509850591360034812,72151925796941501508868751031480911222275317641317291752792351735492237972027879601808571106809982381883968825341,620619780107341603640916986545872615034225939996853288923955000817982492728061308033930094168423615334866307006965758,568963797081648111225378722830232650675959440781832425291266732007042402810264571480924030177985001793535]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 284719937800747014534013255294913053415634272831848542339611894787190350535627818594940177722658842923491407854816585405132622271239334353915648158044190874049783330595814828298220979097255425546840734787484471812866620160923407451947854509383336305950327677170448918490079192369440068405353356209205190014120742803663840074048298564987921307913192266304963779480656225510303864942017418424679314272360895168612287673944897190240843499834011215130269767114320407937479613668419193127984418264293835418372717500029172455427523801766030859237587986507245685605802779459668680824856455287632783836932414965732328417047488221591872470410000213372444625911056004120543122044634757289220492470159122604663049617758624775780127191643261194366347407742351493884053869902687871471541056736434684805748022708742862200683513578580259918079264365714535807548957240943210093231027286599257110233187594258445721659983094824580882052071245942953586749584007693201564738722207374968920808056267789059202795721020179281620605484303104410613636332748293501736530346374522516022243196020633393990992611535738786834996039353764597524815623678025981884834843124864755638213815612744540873769042039837766609918362017133500931607046876239566097109495119997181145729591334790068675154222402559376460119751896641284599365798813788894579074568729091881204230030519889016652751413383982205281161236189647278317684336900348781492815078009942441547437481124953633364633375779583332760030734167015713984026030646821658168264526835146157895640836184236719163888901735533012311022871320325843106400025729296156695953439981782355628427245166161520027646684234678342523844721856626459575830943877418594124568650693042626199657790877109979782476777549912809333328762593412856847625778453947928347908690079885480115683577338826616912367443891317704558100692696945062736166312338721890986247523497844103617874608336840283797741087277016630813886964530643194252670817481454160820908695798437934179177639668116466893175029856348564162180800799131019723951307404422334096233607428890853559026662001723958593009115348812348176474241312006956445188008249892751843334465697970029533344236707019140569298355925251835267607336513958705490655926208826241810503246380567188873667474881562138972083250728193783527503849096909077739799760964209234979364521451730433608582587008380315706477454264344737627754228369844055443942936500730960223033600805737864881870957140983316323365080073371174594497442920540831979874768736315366228044553515046335671871041232999827674090859809211659679510806701579988458036840288633936397729037855614244256254458817653436209779627062086424738549228332424244682507299767163946729882951993397656876928219759006784513628639683591936231639344937756855433886341657906159087367324833554458935697973549077090332824858999671848696839267860899210479826347683373559834371604321210476132323956620277606570973772845030672069346447558590733710707069356192217879434208998725231553512364932442219713726236938131795895247491703969783922525130454470844591177215278963531735436130385912427545187342123095142534014323915548580164167587232976244449605384662978255088704090117099672099116396)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [69453588510943372952316738626737384115717705173563528477937833496953418301884264137771841132714633216,84326733843337401075617744198728929965714624798777225385428949957919853267901302159308927518309203904348651890689,4660951425692861327158302497425265874337459738882963422722186126899303436741856711949012289992806102454085634,568963797081648111225378722830232650675961087090153079614782521759234393994068740972751522090547731867651,74556833401701907201482895889620885997912276123374534576261566863563247458328389693381538878828656953195264845914,568963797081648111225378722830232650675959441183812177555131556924202081155230417837542988980238139107424,4660951425692861327158302497425265874337459738884771228018983970230625122193529822418238641665801480831084826,4660951425692861327158302497425265874337459738886378509378160882444239591191451381162774565488731439711234534,1633829188361797481423285119029192888612479804753580511007012052697310906648229864355810879988,40242836246231324289216501672094197,29856964834787577542178960072681974,4660951425692861327158302497425265874337459740532284580531077076126451500574085950012696630332897836597881336,2308629782568754283409138409910422914476537,8478221253777267206093351883146653334438196432314650378323244526425801744670412011767681914087931,1101591522559830583008037149661566134249877074095581695]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 59871332787314811400043526010931810594651382173877359166870425627402743564137293639437183689244699469506296867126396398314417207168016772946993147039846978198385788008411684641859313560526622224558938864359147402728121419961799175156493338601136312254236708263062372525751222840900859169842719537720016698997412242161912987272558181429212200321606119347373250823588375706877249750187494683649541079063381564143040275394397588232168183552015259710176139859674364155244022113987152319755488005500234302533498966316777138567865576165486063397916774205265834540718764436142447456800811529496925761728064365304241865778552039501373446134262749470285965760887159089489280642863285711819719092449856999927442641927290257811367603234114464787789810788749448514416053193439132290723864320592677844282365653248776261896918466534531623948099389340646917866535106270840698972290816079299582313349402521792969102279007605986766775881099006627007949267324478701734923721256941926955407890153727363372331701984610875614712992674944628873109404168474326505362666648132930155961224511925222631751470011065135948309697481866394235331052427007827165305201285142845926900155389463966333096929541668233458684227053653348503921197395881086322806087613898091833106807120464652263095322098500324561381990780412964058312698834623734903952027388227501886038068072839908532254740959958139620543849818575912496250835530174780702623424887206445244223215266374670596021901985264603496679051725079631214523388957992680266809981553193235569123328562836630440069314590930285540730752638270831642547009543049002673210858272423319381497407130518192200759619253862730516923573054923469037934651480187555401423597440607973737673255776899449400159500880105444994581764331670684768188613452368184849146007469969577799892628328241610512610886940880580120337448470551324374327076906632667065553578595295536070575385512788565308813265159316337409267365575719501961560267838236274165555004042580094260541081528042849902253808546024881355369469680025985048399313105080587994040104359338664573578243292476492524228304509142639922334100916308496766103537359352077951070307949178515656841222115976045009257730102727092553104751532545539274687931450805331613730346009871131798988546906458087235378984275912414381427581915022722564256426591996582337362508028666283343178080376837631494338504764777133122163966850390945614790359250055032628423986353465650771962374486568024155080474221301690119846861215802012350965578470569223459637594490683573846343824577390975304903973423455209003383951329547947669019013672669177643629598182922714476383467116832245925134701080637984999118040291277781548194579349364049381881920033629130545643853238596383512516039059638393695812115283534874763036604516921328195723173770217222327528144376104484095860096446255633803641255395837718650472944415330948076213270206)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6752628889271852178293482094492174186355763287552603440461018502614922430917965180383048340452320670373751356,4842307127363694875730258332841493843968812177958578554593092652355413115197153278529951485939654388393490188492475574918,4842307127063026376688934433599753246763405227231023514529796675688611098908907035238671739180585345393210164944696355463,8478221253777267383958144570682227617061186899035924000450631425409573224604556995067291296180918,38182514079275920859862224494414434957081729782508133697396759072311121365738990335246272219508958577754770614969,38182514079275920859862224494414472013264935851224319926805723739819302619171380012079582015548429210633315134138,4660951425692861433088650450978324579721890839298507773587486007952407563098808478026786513653830909222300347,568963797548903444862428815944977733194049310695191654589832372565791134324456892390704318923673966848700,38182514110636175573416208499095258246203156066150150134708326605651506741079261709644073505444776790356698180285,4660951425692861433088650268823477682174901519921610278206906888839139293042148194963076875724315690050628286,4660951425692861433088650450978324579721890839298507773587486007952407563098808478026786513653830907611687615,568963797081648123659006156933710211009622805370758724625654921464070991579309939863220437710688487582402,38182514079275920859964079277170681472541611762063549679219782692521195547209236672059457118953828405133191523011,568963797081648120675066723649984432912190171165761009629344314341011962713732613827459653122360355171012,568963797081648111225560981438603724304472078692380300336129979826599111951363188618305729166915152227014,4660951425692861327159298236775328166260774021546631283277130244135410094893307384179758156168905281866148551,38182514079275920859862224494414472013264935851221027913354803665866070467079957597842989967440290936661095852744,4660951429520617020313017042442805254733199436381006636928626761836127877479859226502442124122971099600366285,20991059107636742175830215878199979005138083343129554563811581157491248951541005018216717809640868163505077996712553965791954,38182514079275920859862223997091198547295087600159355860761624995143637033939709176180770487962237976080879299395,69453588510943372952316738626737384115717705173563528477937833496952850295374112938479854754463853382,568963797081648111225378722830232650675959440782028626633076279595244090721583000820343875679407824808789,8478221253777267406190225704246937138386816020704002308278468481212561520180413124586612187048790,568963797081648111225500273035721670271005844503357696012421706042177028948379620008117271619418978364247,30506011845625926320829730280680280,568963797081648111225378722830232650675959441183812201500374382953715492274136930080711327645080662158170,568963797081648111225500273031198210406965683470165747689897932856867163194595207049826565988662173084507,86383317097998951235527954462161175635308213525478500482689886,312791155392479034898135253736719256823365028111626519243796948831659811563451682536499905857362043388607594361891679,4660951425692861477916372698734090222647936720155752187975199449363957623652289224466506610714189555560459104,29857420399141067405472844320516962,69453588600580915815080193201449908628327383098301956934973420091178692043481891333416287278827940710,38182514110632894630404235611813010860405020504083888067905725033717357557630190229709696840145096557363961375591,116206172975358248396540484917805324764144264329624731806336603073311365865335722858898010588777130966,69453588510943372952316738626737384115717705173587473720763863010364212689842848141477915680384854999,38483182627596004589929172087745329347647158325665611898183285189918398064728972379905190464250693078227242560472,38182514110635902467477313016269628500502304069311365898479773868971852798899814563290932611189060409198190373849,69453588567986848527576061158819738825953607678762073017239445360081906229582213401539163177439308762,70000501414317122161978667359861201577378383251219325831666878657411051759664835649673148997814037467,573444107586085859280252092306079211256016946878491275552034042768334321545232723870514334531275769097180,4697654129345215367372964784926101062810949778638578889552304342971116664323512612992535193200586118922349533,573444107586085863756586327067107270627202704606107362806502147697395366047422830444587183415642109881310,70000501414317121797728250067537000779979275721809530836215596335134891524950008823628595521837444063,568963797548923816219449346932832179980377761731913883478257422745692632320187491197160544725492043983840,625545030881872990389560214717239417863042444706311538203119080510904406917171607620982033920210192271942094761864161,38182514128554680623901168974758938493260318449543927344077726286712786638453050040280743746746609772340701146082,69453588567983864284600727741375190448979420993395676247401301022473067865200886334895270409996970979,4697654129345215359223825140171400898609290828828600529322263244804165090259264069877874102559244149520968677,38483182627596004523142909571964345443987873489607223320744528303001032881744329787039812789746889795888480365542,4697654129345215395891468453601495577078910982853396943709807349814653747950660669253645555420956547575032807,69453588510943372952316738626737384115717705222633322455460395132348886919178370004332599271481256937,2661934865112302991288184797673535115513129015436887591145595803364765252111202545789282458153313368385254199913373714583252700867567,69453588510943374409540763891085239632034761699915712187595517240099320529644019082956229822003325937,38944762012251852897356971795590130,568963797081648123659006156933709658829463621785223221919526271902520094142793642609947362922409788287987,4660951425692861433088650390269925316502024231884239481957339399379051981988144993254492893772152762055896053,1227449572301947650758430686492848520732877535663519246138973503254282375159037865272862703441531986095094,4660951425692861429014578437600954048590830021599063375524852487559230565433789876163897954004745807928077303,568963797548923816219449161657347106189672539209052639486001120261372354431933739838044495607626006113273,568963797081648111225803822472585785689738443632548339567671742723362175667129606111103781392602017934331,4660951425692861429014578741157801606417436990703493205817476392862179346849296096497792740277345451335855103]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 270150021214889175376477795173365722981823226739290443073747933282511124661513230027106363394446121967015455947007172769478739905462567657968325874558613964404384170543021531062979618260343550578646381890698724001965445435105029822701142360485380101681431573545109335622226142014618482523206934703249978819628003582060781993182023168530084844196892155437289419147696373503315973961676738456858581496512082833566456811401747983895962102304590278699354316126492707185883587706829035660965352500951197687933652916322752212989324166695699488289418999758718919188903336399400912384094389985516854025150681139508427092963472714551589150801533891058360220584411529291054935632441775132257335446864599981321205267503831568746545299236959001449429128886154789443267092935997917902638263815580840266648003106323029469856439565874863501607469255316748342891892745675551553963933735672200011383525787758985259225710054975346149936739013016822424620549992494257967545438946208043564770758623993102309248565942765139898976622996857215093777662066120944877135938135825370045041014709699977422558841600452258625392636363084362589556532779077477866996713756437328337529819994858908109188929149639968582144609982533313013209280484273891357650642582944912925199534377922577392526643611444181980890843005154561839866253009626344420399268523115486406581523886999215461277313414079714697908755976407299876230347511518807971703331496804191451554147871871107623244467644172603613966024195648382141836473487421206972879087996945819643809638570602478010260093811694390435730523250594817449683975723027829298481066871991634775099565886960392952317963458956416402752961211552436111949379322531199025509531454305458334463443405086760861015571229867240494547795022034925532160465965527476508293532421998082475358251462879295166597000901293851833986221236942154287399912181333865826032204180221331127850426177341180814088936303747956587720637888463240512887266899087631166936551463775923713801733030391088572436247586877731947018664536720349495758980531777769228177713525485791750922718681061038635903473982936047458684311397927406029722950472207624585602151042225257012877438931355593355313608850626802764469846994900937633884921382965608582839421312804831985124842398221161927085507762891705675985174344139048921334732893119814674416121861972204195147867056320979196207664624888121441316848685817657354828111890764075857815950256071832238425724723216217046703414608788596102632746012625721620124481452173520234827952224211149797119052527948312837369230890866979901826818548081284864416541855707861183521237242853968447361198066649082389294523240049203864505433041345518607235888057509674175256003544988240287831756041088295246010615081274321638081060529657351931309116167147440607708135028605958688779588067144240278558984277502361530110834576829877990979021203830472733018012624825834205217922394611595778407973044248819292248925776962279540593748207429475507347133455411554288383969824090264512142825599602984929269373596085214050787887648950083401380447436639389871263780074595225271293451592254895123146565556021312881614317123302021613528036368976700)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4660951425692861327158302497425265875000081314654026898047379714838941799996465799056741870215577737162239009,8478221253777267206099686250770218380902660629050536789256836605242636664899014957899291973233770,312791155337428339856302562460285952063970930616257735395669075679316524577845567038040802946875454378674160761154667,568963797081648111225378722830232650675961087090104033771164106808388572791062201861291669508662195498092,4660951429520617020313016981734415037770304491002291395514381623123402201340591822112545903633464818755808365,568963797081648111225500273031198210406973911796519527406524497817225229006872521195088606040314356018296,568963797081648111225378722830232650675959441183812201500374382953715493004323488898609718685443379276930,8478221260739914251304102181501005192548172900938471211606350551482443450079244312119640967982348,568963797081648111225864523448490534607763082577719749263526294044738050193528233841975366290384378506511,4660951425692861327159298236708631922860079892981850828798300507297798627283798120168873479037781584786861336,38182514110635082114935958286299055449583035484037866952402423627959945468500311561096959218983150903471594646810,30507051717676777895601103960845595,69453588510943372952316750387202825488140952338656508409283921274822897914705586976014241700973227292,69453588510943372952316744054822945322411515112118265746663960549120611512487241068177616268223950109,69453588510943372952316738626737384115717705222633322455460395132348886849853727804351303877130300702,8478221253777267406190225704246937138386816020704002308278468481212561520180413124586612187049247,568963797081648131617452867825675046336026040176581670428107973523272530989227633652639779224840814308640,591068275459996464105446095758661314969054637723324161047438016632146314846473825140237562685614857029761647069211938,38182514079275920859862223002201892116193587155528281324209683724858879615180199504591357414560247335500128562467,563979396200002139591613800237266697344719863049613401298165010525145008130317104086776343541304988157502260343057700,591068576128544786375659087864694579926487806557683824050253671920269256647282804904554753217503578106094653171412261,72151925796941501508868751031480725946788918917506502021258847459751456215108459661619849902653290594547697560871,72151889094243864628509955379719827913664509604934470938231128407497728709124892714820769362385466958943287881000,592299588153633791580429183729778109546318862705593120169373069171194833045988303256266685564146354294063167568981289,568963797548903444862428830778125289633687250005549797510879044574859163210348242627885192687948711177514,2562385144975188253885524298984381078274986647090371875738449314665403212034124226257986980522556983558005908795614670124,324943220838904173440491604809987992718412832445431808840104922849917903940022082315282089630581080014492628423992664340375383341,8478221253777267361736919939577646403956819445735964780641408462450334696411473888489030695038254,529502640778161447309630005580794178833748410781269723788845499087005581034102799977246792890677253162276285405310256,68845141137692292437378445697740450008831191701697646558682191093788806779728845135666135725278574805148296654133,4660951431434895285034353079883213655255848790942883901018886364468986401164189565094207014377407471715200310,19473232726402968975065963192692024,295160831571262357014428915179654861740027373997406367678922391554484650100108930316808727888295141648759193364289272862696647998,568963797081648111225439564633744241934706144095516109366969415889240655885642915787259549137861995507011,39665940690084158440009247213409751301387197862636493915331092250280387973093052879056899288356705287752560795445470850821540,568963797548903444862428815952214738771381571904730471799750485188542577493547939626972098103644373757377,312791155594331550297425453711447497058563029916721981017880540298796513815099163009112253564638522665352208117247478,568963797548903444862428815940454273330009148657565402770178246711554283415301396027400820918812573543927,72151925796941501976124067756990828095489992597570551725459321909632329835575564693614225494373321147436910095868,171958756320718704129178720422841473716726117428268255330393381148254423074693333931413115579040002100507730170988243224438615551]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4342579878973433911564095797375181871416011625155181281332409600207928707654318973953394094531221151789989952532183864202822945847635847260431781505005200750417873163091897780361394981047844001054794449485600553845932858193421680560706581063049130781888949343270151380503802615345728620150597403328331537065066316089624547175764812261475543617027896515006159017855655167133570225262533387011688735522568810585454898674124223519106897563829217584064342137812025579902613640509687457856838139525548807822453829010185911784252015649694112276792744286285392122614613615465087485265276662347070298771103944190396142263028415452039545210818790502915506628402573519270136739691705113020514524399045153354110123358629577084219441938158479386698876894500228563639714090062495452961325219177909508565799723149636030352883678019928212507037065130699605768657931788922331859480778945271635585354505328695306676314375711752253682070755466006963585838058969998318213367681488144788908543608197201634815700391102452890729706466909537381067790261444039324412849363491755513861232355863614618803840207855369103410981206405911578245356876558582944858740823181146955986154445141936097056467104978872629782674304666577484920369453589165301228840566857791965235916337222477071491487653657930461502004454862581152329135619270873511382437382737285529857123226513274926110878647615683008294998886616359864518757004823982618414456197582745552047434780249409751920273808855533137113386736804904128119924564490105870773280053877259163771424342573458516185095870696002704954076588967025525948235701719217059137423014783376505261241492640398050591020010169283623481199233731277655905115999198758456532246770689135647990891971040920677513154289307204623165039972653574251337600805175184314755229568384396742210185198327988318536081530185598827552019175051367292318880974381605282316813902778191385868055454253828566018310739079832811048374677145537383496581723800923950020206178851142363722056221776312640785713197632020761575285424155976855078139523259898967481620443032904503220879313588033405018460013775413025587930222151871296643067348936059176576712974921474899798070698149322959433895682831804940689827532909784096338007937558469492062466143314260242333794965156266982175184270668189940841905509022190318279834470805111224470832379610931147408776032873472719313072157249034655464762767489812103194163854384884489439081396337821573776152385746936788246766647876774842307185777556609516626119208204225532168161359698297512998962163722222352564125268905678000347294207509468716266335511200189913418230734322064053221029666248239888806064841824212418802287580571351636071901518446218082065001814647979066685342811657650385660254032999693512666347135309938573339222559463749383850888616369474700527326864234857000080019347793392621104573397536087341398328361559781521385097890732991927866799660026153760496093522894136398642507706952182244347796028287672246969353242123806153536287586132990244987698913382384223909174900886919870317344992170724479086263061892297173721)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1034939117892732813243817368548175455864037650429034470010161685374519167663528488178620149571,1034939119167624134054273520091391715036122898149617220115696359077834711626295558399777157099,69453588510943372952316738626737384115717705173521616995484095193967604434298931020960908822762860543]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 21158120751509004699420032120883236884872726901554770798125191568947179497945655138316256519118555303596740000520774641247803841592330270080144088894743038214366605787702631394854471935093192811059379498810172934372962401777363399819591198719320476362976783898821206110818044691327032386365818550877255911882129220425432210883415228514714785970682462022553487493837641798655241075613548623929799054062927991520336363475646538425059613807554335234953922076227039446929005319759235005334283662351794607140728592946305323752429495246821514154569789955410248815978229349198581193847781446079780811520481644668376535396956177416121425848694961977631059472685960841228157186898658617978816587119084948945801452139842411565182595360697933370584078388133589066467569679812162915545608788999119613291433205085112347207657107746510182151153170434826379618256935908597829447318063643802779122264889376118794113872146159603097024363602685015167489569363398988316459989212921579785028534094717450370561143122998163471127761123353388541963134431533305741493354438078465628797171213858391966524295918604767686576829191712354214348568678362726978463978323513141000304946906495281256857073097478457532337039864270792256741542814447349167659160216074647473304836147442275903215993412612383365466638681202730252863154493208079040327710200589997239782727063731083685002755813855572641956202722732693511353514251196550630382008181027615277330748075768015810827672710213715434538150686275160024463958881448581624585944070700743411319964704545823781399089568860255709887930859163596807319499091449755432598066385255610612619629803195903001755996826188133059661175447126941956745541632936653405348714545491064656052424942624943133831441720044582969108125213223647252435123691804449366166852409718182194404855687157901614723991276984334174717011856164284888860103012041097438702082509481382858640503910873502377257041752685445904293765611711941516258421799613862218063402941212970829751416306582803054395928413625178133559067009277439622810039387645988593445859085301617913531204553339823495731304686629486643516806257499223316750225451463043207592874492044264565793811721235846638545036787137101672212923186474210443087721824175191043156096428347124239042321802186263106135002878609436116590032572572879443608078081581620172284037481965419345266900040092745011765849384024604272250076362530175363446051799748227064561671644552976901530893161129105558531540336766638483928909184885422645498870658417136124080957126175250742235005957394682023386475888327673193010298204504520259255073420165464811579821631709547835431853794800832542675932975317829960645960785971617965701930567831336923769357049530190953385595186611310987028944007230046455099534143411781542512721125256970774904723324906797183189495905480417961184180)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126335341539640235991676924871603449202153033499637996827412315097104238033825996726186031]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 48 s16 12288 (Replay.Compact.unpack 48 12288 188613852459594727861215484069946967133736009008330254517931151075047215157114656511677077663026349053001442668239904281476187677031072725379325289246554759641711003318093853236218459912574263030657572156434469465436545203907429740503916505435553249552742739655948)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391879435199927045449474796670066727940388949268296368136 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12335
  rw [show get s17 12335 = 32566525367594646634391879435199927045449474796670066727940388949268296368136 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391879435199927045449474796670066727940388949268296368136)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391879435199927045449474796670066727940388949268296368136 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391879435199927045449474796670066727940388949268296368136 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b72,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b72 b76 b77 b86 b91 b112 b113 b125 b127
