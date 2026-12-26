import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4210959) (leaf 79720028971023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 15944596496389))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 48933971894293)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106112023) (.fork (leaf 4342039) (leaf 48929945329673))) (.fork (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 54428308889603)) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053773) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4309293) (leaf 34637770743847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 35737416605713) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 34638307581975) (leaf 767577834835412069279418597398)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356146207)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 4227397) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4391243))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 52232104534031))) (.fork (.fork (leaf 52232104501263) (leaf 53332689952847)) (.fork (leaf 44535523156041) (leaf 53331750412365))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 53331750412305))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (leaf 53331750363153)))) (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 53332287348809)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 52233044189211))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 51133398294605)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 69825498701903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4342111) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 57731273269289) (leaf 57731139051561))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950410734484999132217384) (.fork (leaf 891386950410734484999266435112) (leaf 891386950410734484999266664520))) (.fork (.fork (leaf 4276585) (leaf 67627146567755)) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 4334095) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 65428660084791))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 70927023841377) (leaf 70926889394241))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4571525))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4407695) (leaf 114908697059465)) (.fork (leaf 79724190703633) (leaf 114909770817679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114909770817673) (.fork (leaf 97316510965777) (leaf 114908697010193))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 117108525670533)) (.fork (leaf 1005262323854377006304043515926) (leaf 4522391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 88, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))) (.fork (.fork (leaf 103914654638235) (leaf 88521357615247)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))) (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 4424097) (leaf 4522401))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4571559))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 95119232573485))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 96218744414351))) (.fork (.fork (leaf 105015105872015) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 133602945179827))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617462112307) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 101717107728439)))) (.fork (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136901614297257) (leaf 136901614280873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 140200551833775) (leaf 140200551768223))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 119311307448517))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4538823)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 4489679) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178546321))) (.fork (.fork (leaf 134704470319301) (leaf 134704470319253)) (.fork (leaf 136905641107669) (leaf 1163737993836125587323841855574))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 140202699579599)) (.fork (leaf 1183538385630951721292142985310) (leaf 4522463)))) (.fork (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 135805726941411) (leaf 127008828350631))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (leaf 132507057873069))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 140203907735787))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 135806129692899) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 136905641205973))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))) (.fork (.fork (leaf 4424181) (leaf 140204444672243)) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141304358969591)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4432411) (leaf 141304359002353))) (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 13825564750))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16643981323))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 117657408552976)) (.fork (leaf 123154966773776) (leaf 136349106503696))))) :=
  ⟨⟨⟨(jointC h 4 0 47 0 (by decide)),⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13422977096) (leaf 15033589856)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))))) :=
  ⟨⟨⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 11 0 19 0 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 136349643374616))) (.fork (.fork (leaf 11677319203) (leaf 13825761358)) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 116559507521576))))) :=
  ⟨⟨⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 47 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 136350717116456))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 123156980039726))) (.fork (.fork (leaf 136351119769646) (leaf 113261777895476)) (.fork (leaf 123157382692916) (leaf 136351522422836))))) :=
  ⟨⟨⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (.fork (leaf 136351656640566) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 123158724870216))))) :=
  ⟨⟨⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (.fork (leaf 136353267253326) (leaf 123159530176596)) (.fork (leaf 136353669906516) (leaf 123159664394326)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 47 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481739)))) (.fork (.fork (leaf 3743883) (.fork (leaf 3793035) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 21543125008))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690608656) (.fork (leaf 25569656848) (leaf 28522446864))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 2433171) (leaf 2629779)))) (.fork (.fork (leaf 2891923) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 4071571)) (.fork (leaf 18321965080) (leaf 19932577816))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 23690674200) (leaf 25569722392))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))))) :=
  ⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 62 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 2891939)) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3743907)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 22080192552))))) :=
  ⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690805288) (.fork (leaf 26912030760) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 25569902638) (leaf 26912079918))))) :=
  ⟨⟨⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522692654) (.fork (leaf 30670176302) (leaf 33354530862))) (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (.fork (leaf 26912129076) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 21543436342))))) :=
  ⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080307254) (.fork (leaf 23690919990) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 30670241846)) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))))) :=
  ⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2891843))) (.fork (.fork (leaf 2891971) (leaf 3285187)) (.fork (leaf 3481795) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3793091) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691067464) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))))) :=
  ⟨⟨⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 23691165780) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 33354858582) (leaf 18322554976))) (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 20201603168) (leaf 20335820896))))) :=
  ⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩,⟨(endpointC h 47 0 21 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738474080) (.fork (leaf 20872691808) (leaf 21543780448))) (.fork (.fork (leaf 22080651360) (leaf 22349086816)) (.fork (leaf 22885957728) (leaf 23020175456)))) (.fork (.fork (leaf 23959699552) (.fork (leaf 26107183200) (leaf 26912489568))) (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (leaf 29462626400))))) :=
  ⟨⟨⟨(endpointC h 47 0 25 0 (by decide)),⟨(endpointC h 47 0 26 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 35 0 (by decide)),(endpointC h 47 0 37 0 (by decide))⟩,⟨(endpointC h 47 0 41 0 (by decide)),(endpointC h 47 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 49 0 (by decide)),⟨(endpointC h 47 0 1 1 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 22 1 (by decide))⟩,⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670585952) (.fork (leaf 31610110048) (leaf 33354940512))) (.fork (.fork (leaf 33891811424) (leaf 34294464608)) (.fork (leaf 18322751608) (leaf 19933364344)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22349283448) (leaf 23691460728))) (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 30670782584) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 47 0 35 1 (by decide)),⟨(endpointC h 47 0 42 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 62 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 37 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4210959) (leaf 79720028971023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 48933971894293)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))))) (.fork (.fork (.fork (.fork (leaf 48934106112023) (.fork (leaf 4342039) (leaf 48929945329673))) (.fork (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 54428308889603)) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4309293) (leaf 34637770743847)))))) (.fork (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 35737416605713) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))))) (.fork (.fork (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 34638307581975) (leaf 767577834835412069279418597398)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356146207)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 4227397) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4391243))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 52232104534031))) (.fork (.fork (leaf 52232104501263) (leaf 53332689952847)) (.fork (leaf 44535523156041) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 53331750412305))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (leaf 53331750363153)))) (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))))) (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 53332690018391))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 53332287348809)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 51133398294605)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 69825498701903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 866625127531762202371785605150) (.fork (leaf 4342111) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 57731273269289) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 891386950410734484999132217384) (.fork (leaf 891386950410734484999266435112) (leaf 891386950410734484999266664520))) (.fork (.fork (leaf 4276585) (leaf 67627146567755)) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 4334095) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4358525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 70927023841377) (leaf 70926889394241))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4571525))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4407695) (leaf 114908697059465)) (.fork (leaf 79724190703633) (leaf 114909770817679))))) (.fork (.fork (.fork (leaf 114909770817673) (.fork (leaf 97316510965777) (leaf 114908697010193))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 117108525670533)) (.fork (leaf 1005262323854377006304043515926) (leaf 4522391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))) (.fork (.fork (leaf 103914654638235) (leaf 88521357615247)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))) (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 4424097) (leaf 4522401))) (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4571559))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 96218744414351))) (.fork (.fork (leaf 105015105872015) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 100617462112307) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 101717107728439)))) (.fork (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136901614297257) (leaf 136901614280873)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 140200551833775) (leaf 140200551768223))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 119311307448517))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4538823)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 4489679) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178546321))) (.fork (.fork (leaf 134704470319301) (leaf 134704470319253)) (.fork (leaf 136905641107669) (leaf 1163737993836125587323841855574))))) (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 140202699579599)) (.fork (leaf 1183538385630951721292142985310) (leaf 4522463)))) (.fork (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 135805726941411) (leaf 127008828350631))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 140203907735787))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 135806129692899) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))) (.fork (.fork (leaf 4424181) (leaf 140204444672243)) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 141304358969591)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))))) (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4432411) (leaf 141304359002353))) (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 138003138699351) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 13825564750)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16643981323))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 117657408552976)) (.fork (leaf 123154966773776) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13422977096) (leaf 15033589856)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 136349643374616))) (.fork (.fork (leaf 11677319203) (leaf 13825761358)) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 136350717116456))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 123156980039726))) (.fork (.fork (leaf 136351119769646) (leaf 113261777895476)) (.fork (leaf 123157382692916) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (.fork (leaf 136351656640566) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 136352864600136) (.fork (leaf 117661569302606) (leaf 123159127523406))) (.fork (.fork (leaf 136353267253326) (leaf 123159530176596)) (.fork (leaf 136353669906516) (leaf 123159664394326)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2629643) (leaf 2629771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481739)))) (.fork (.fork (leaf 3743883) (.fork (leaf 3793035) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 23690608656) (.fork (leaf 25569656848) (leaf 28522446864))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 2433171) (leaf 2629779)))) (.fork (.fork (leaf 2891923) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 4071571)) (.fork (leaf 18321965080) (leaf 19932577816)))))) (.fork (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 23690674200) (leaf 25569722392))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))))) (.fork (.fork (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))) (.fork (.fork (leaf 2891811) (leaf 2891939)) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3743907)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 22080192552)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23690805288) (.fork (leaf 26912030760) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 25569902638) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 28522692654) (.fork (leaf 30670176302) (leaf 33354530862))) (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (.fork (leaf 26912129076) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 21543436342)))))) (.fork (.fork (.fork (.fork (leaf 22080307254) (.fork (leaf 23690919990) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 30670241846)) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2891843))) (.fork (.fork (leaf 2891971) (leaf 3285187)) (.fork (leaf 3481795) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3793091) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691067464) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 23691165780) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 33354858582) (leaf 18322554976))) (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 20201603168) (leaf 20335820896)))))) (.fork (.fork (.fork (.fork (leaf 20738474080) (.fork (leaf 20872691808) (leaf 21543780448))) (.fork (.fork (leaf 22080651360) (leaf 22349086816)) (.fork (leaf 22885957728) (leaf 23020175456)))) (.fork (.fork (leaf 23959699552) (.fork (leaf 26107183200) (leaf 26912489568))) (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (leaf 29462626400))))) (.fork (.fork (.fork (leaf 30670585952) (.fork (leaf 31610110048) (leaf 33354940512))) (.fork (.fork (leaf 33891811424) (leaf 34294464608)) (.fork (leaf 18322751608) (leaf 19933364344)))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22349283448) (leaf 23691460728))) (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 30670782584) (leaf 33355137144)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,186104251986542214890497141950568992776,204715715923834479875035254791665913868,26611551468874179003327384360587277,2795589178279578608743152335584827031729545696354209435666,42512821916204311943080085215842323,32886730854116157514563312765433374896712696565784,4496476306026850073976747790361,1644360053834124851059899494347431228936218,22068687851214777970012097658523680,180781498580256658232740009300354928674,43567269502090665129625028923592740,186104251986542214742670987781759832104,180786691055414826934773596026428461098,180786691055414826935007816193742737451,3169205089899514502266808700972,145237708845,143085244462,24989711405599679413259709092335666,147387617331,139865002041,149533528122,308312834365974307799765051,3347527697054309484932488564796,148882298479669848091558929442999242815,42918648374063510722972253082226753,3288099321908733349556975439939,1484759985806680735895459857299617038740705919328587845,3268289863133344097525284802630,217629079942496937877180487,1393966071032206892330924618769496099524682,2341300881777161219535163002824500014649419,233962301564951795799709967101868380239,2206991148294064896001969964121238533673771585601999573075,40648345780556591932503439260586069,3169281252668872079474821173334,40242826357218858161672763693600855,25962752094399687139706235322404957,225985960004859882678661500509356691555,3169205088866370713557492830407,43162096766047774152942870219264234,43242750948432238402841872903016686,180786690857339584946068513693184037103,329669314608361220000863092695000158448,4199373111202938668743448072433,25962722349988821341376621411569916,2341300877963929563555027474510490168103165,8511559391529029446507233243921650654977380166660194180287809650481895067849744258081726680535295,334986145461866096401557601740264313089,34888101785837554388561591848636674,40891863459700451058728490971697412,1481023850744702943302068360190755915174149,22068687848796335998934887491473671,827662427258572401453511522205702636179724,217629081023360848446099725,34401314102605517420796239815282969,329669314529129430118844100839923421467,101033011308319874117985477215734141216,329669314529127012267078770800868200737,44542568424457712653901311507501347,329669314529127007691781828566540882216,6277865082086712328311685963819306733892847742378801107244,419654286575275041481523787172770550478467901141965081861029630292,334986226591504507170974256626002563417,367306195423749415833966924813499410786482573951834776513437068892518212440410,30830530399281991810323858977591649,30830976061325863755319076650914148,40242826342711010456606833787801958,4068701553611273054774433488805886026532689896599093352270105461140098637796217192,220046931581730594809975147,42837340469862738669863241236418929,43486615319706200879726026239840626,4061290859900084857762045865524391992063257498917795691182236898756682987303080310,45110475893359959425771834543509880,45434994447018386152554990564086137,138791063930,138790015355,138791850364,138791981437,41944676733798531495709248820711806,41944914447302065171209562179834239,139867361664,139865788802,145238495619,145236660612,145238757765,4009416003921767162717565144481437817711815664450285383481903178128047115420569990,44218049870799285927118155486925193,140938350986,140939399563,140940448140,42593713841115384949275560861864333,142011306382,42918232394773811676058716882440591,143087669648,143085310353,143086883218,143085048211,143087014293,143087276438,143087604119,144159052184,144158790041,147385389466,147384996251,147386044828,148457951645,148461097374,148458738079,148459786656,4098344328456026000802867660968110130943127012673497336664206602646124398984040865,44867086978116139380684467528077730,149533462947,149531693476,149532217765,150606156198,150605435303,150606221736,150605959593,4157629878145531892859736005292558339764001244822305305452408885658175921359688107,42269848960903835281478738002481580,43243404621879115461828206064210349,42837994143311386508185462827782574,8762595218031459531729805416698287,151550165707424217202595871366659051952,43811946032154885476094455557788081,44217594224227918884573400583508402,45515668438861625791706024665813427,148889438561396113901364264429764612532,44217990394058842542234905365320117,34401264526974030852492955592593846,25963197756440607443559670334099895,26936753373896771997326899487871416,40242806545342526425211840545427897,26936753373896771997313700248064442,26936753373896771997326893313593787,32291636424574613711617968346075580,3169281252668908119266956415421,3169281252668872081673844429246,2614616411533125862831633338815,3763492480381300689683561189824,2674044787859293618926168248769,216680227991626147812073671582868935106,4516285764802221305012859179459,4516285765982939033117443494340,4516285765982939033116906623429,2753282622960706511864854680006,3466384448673483194015612342727,4952064842608042356492755145160,2931567749578026538715247284681,2931509719957967308410813944266,3248480404358026903089242706379,3248480404358026903088705835468,3347527697054273456135469601229,5051104882929962842485103202766,4516285765982812925730270482895,4516285765982939033117445460432,4575714142308998702820923478481,215350837716757361801984392577199215058,3565412400770423373424914338259,3288099321908733349558586053076,3288099321908679299764377227733,3565412400770423369019350585814,4575714142308998702820921643479,4575714142308998702819847901656,4199315081582879438439014732249,4199373110022220940639400628698,4199373111202938668743985861083,280485769175771770241790212776003834332,3565412400770423373417397096925,3169281252668908119269104423390,4734153542523806885168571945439,2931567749577900431328611144160,2931567749578026538715784155617,2931567748397308810611199840738,3248480404358026903089244672483,3248461060364195340917863092708,3248480404357900795702069694949,4496476307207549781085215986150,24014927634359034497631122274652647,281816538684205374286563181400411247080,34401432955729768767786889899151849,4199373111055364716153771659754,2931530272877618485211369181675,34401264525766285732600836907078124,26936277996459205673996728802873837,329669314667782341886975677055876207086,36997502145959059064354061806735855,116933601584033242607104381085009596091044570010096,26936753373896771997313703469289970,354244615838900883189965544579389297140,1484759985137642026444994002446335716239624968705839608,181245115373247317113187939999496747845991951405564,265862476172014914599450145013847560701,4516285764802221168644692546047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 141736015468389466709079162768640861311860700165214285211946861210991017373335175843205270654390537058991036189456770325441652275239490959029618901579397419340304145446459559612893109192102578312184931862623057883996975537369340347385394096175423256614301757172178377500590933986843877671778293830967033469295532655987545541386098312963602381133977402322339818380977440001263311003137148925213840675749256965009248015150145559712357136234508910115041731539975213340268784385418739505288420964846846788749464449769480623924034450874683102000176762426278322751698046728281766180429215817299128732893721373585029556074588061046876427817391309043094549917981456737081853057561605551218034792741107506687756548747958990793070011546789117662621741550810984249995335203715809339433514122285600300292915158677931959532879184605783854526778466345243113741469641392074976909538112352907703557102858282848476377492731929600775856518498451608809356341238223632503571966543735768082386257171792504036322264862475198351658117048296629272601968436237985888042649728904397757094621005128132040724394017452023763906375139767456315539692358394861470790486330445102840536166706566517388850083266457096686655524893183061358262983447515826063787165896639338016633612984028130817032056305107575259054882516375592365410232301669126505547059584413093023261950737905305667717799172083387395419754950393611673520263700549815806839707684534127897586742873509701903583850128896109283224676000747226123017621960435345065910735630767235624458367640197260953152266663326056006827076859149379038960837496310034100207445741190316568387562221679545254094963682558825626290133780048328859079362916073027705447164940885499608724990713225876959057844772073618298338853333846673485613568604413470117149415983910959722728117189135199062509159543112109492051212252327799477981980461338518790370962549437085349863433584660923490264860143752036831518311375804859604194083663169452344873349161232657731414553013195576525134520250787252185684452110248907834858661425090680035741156476167944218074614542244349528705810952714564702021865984275508212423279084546436415004800333388751614408274622668212228875499676519447858778760944524943042401426725247368644564857814420669214417317470697806331861099337505872585674399451760864902598266485980382310722574002471022027313839907628363185156483965442441016837112311118376490413937400431242119368141202937160305727539424943373241621005803068341870380998118739046703095675959700238385966505562907732775310660981472806914037289421732378012013928096974552305805023615392262162813515882664959699333246896915448130739636870824794419259654187199420032888061590071340711919406485561665468625912685359755020051075493792164665692459689557348867015140985088285864971776454653877463540901204523721025165332206012903848720268965049530170217854158885200884511750391761399479022858966455092602591181560132555542385696609531094412590634485805808802043026511567901590846510416801843594547208345528653254612226906917932047357573563820652467508970903997117523110170109805627053512462029393847642909780010880910047122669253374161885935968544864267876950608166946642753945482516084398749385884977545252013327002431533176481815303930879181231552297379518684834816389645743898327412436959584663221423149921032228223719029495866270122509078918699405309435355689412950489838039142596666303939144230723779847983622425145557631581813092804541682245801998507317036975757554627961356081074630460190053262525015968730568583629559079427902093755496096855608165481115330051978071498760101495334221963370738382976969971858444219339548003499307838815565756127819772016648280992736732290944519061209373364360303662322761369560662932265753870134550061266653632239686519132279620111249472891327340095644217338320129204392078031542486411872856012747132086192424928875845376816580006)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32845135904127116691376664804206043005946306410095640994487576352719286168076640326148,147926982216572374331558632250847559784659579358978871643166304505522888072461918426754107693960532488,4061290861004593442665622553752606509358757228938610511104424884201164719275381258,372203474579307724337596985681841820172,25962752094399687247816819930993165,233962301564954213651421260552936100366,33330803127183548959106530280740262278846017353467349022357187881362314328441409769999,34059303961768197360701328495799081868836919918111901342826617535014403435393362956817,25962752094399687139712835882324500,40891863459698679306395162180882972,30830530399283615249887734573470237,233962301564917944105729211220783796773,334986226650931676194563843172215820840,26611383109028836191610010159288875,3211666673355196804509224523548354820213674541,34059303961768197266306958761599075131121974989728443453910673341842597683003988644399,150115300934873346710972351893234211220851868459959911713158751964725301933096524629986307008747278897,28559851265248772599960081387229748,41378651200962698327480341269287477,26286993318060046824709804441834046,40891873363221060489675852337549887,4516285765982921018718397141575,43486476661956663344217073532375624,34401432944849288871359028661457482,34238985495089327422093531833012811,33573636738711764998577093284893195404461373279965408573597720239407871611702686519885,233962301564951795799709984695933473358,233962301564951795799655930503409701455,372204042546194121397460360335843201618,25962752021863400093087530986476118,24014927625896553688260121381278295,265862476172013705378482625205320028760,751327671079381300143742187551609514912241527158018649,34401264547527393225536329593557594,36997412994932236667391094057833052,3666789717468756055520180534594975302442822852179804280407148453794401,11240909647793338245559957897831933917141209698,40891873363221060705815666282467944,1229744545258482456256285506709375320956267664986163450431187703173414177379749510979820070495376991326827,69726694535405809225779841325403269471745992912220192368399109637090370434221631784660480279696118382,10544766676478624438165159962418319496776630366195948196463,2700651025271695116664775025046064295481969,4199393671353677495840956224115,334986226591506925170187436274468262554,3248480404210543035688134415005,334986226591469448026535107444248154828,763342680545015778468340537137072153325482420780929946,30830530399283615249898732911465372,30830530399283615051696364278158237,3049094187148236516265884678856758157972382,26611393006504373730557868005102495,52093929536524157817763,4009548080819773867095863943596034599784079645456834104726094836664696848610497444,1219649107031430015179246485289451822289831,26449272401930184010181749831209896,233962301564917944400877120798183134121,34401432955729768821830085965386666,180786690877151461277913056608269046700,269408099157023010857464874322448136472502234062623662,362234832558000212017263669949102101424,25962128096455789640779783964758962,36997502145959058812132676432303029,158196306419287889152658631197619295159,269415772397458143863466829732639541073837354066744249,150114232941355386255931140811449448572660849382286261258859930574311021137360537261759311500303930299,2700651024622628291532537856485110651982780,3774812185477708043986095776640782829311684301041583560214602410365887,24015403000916416018380011912565696,26611551471292030570492455897830338,3169205089899388377286107468740,180786690857339584946068513695331816389,2700651025758472939898859693068292361458631,34401432955731096933360196986868680,904032306555553959085484315401121974477038676600951754,3774812185477708043986095776640782829392813939456190241910391952380875,24016086405474498940258565040116685,30830530399283615249872344632398798,37484418605178179447921781963690961,24014927634359181999515119844037587,25962752021862366931282223063634901,34401432944848993723440653826003926,34401432907372293315395946845311960,196739779833647096794409754901029819354,24014927625896258540359344638301148,329669314667782341886993695853505942494,24015095995414188626730668753359839,25963197680277837977869680838185953,329669314667782341887047811617607128036,3774812185477708043986095776640782829392813939456042667957801739097063,3288119872614595078127415235564,116932263533857540553524040141639520927299076887535,24989711416483701102559725712348145,34401264547527393225527532158751730,24015403004542750683297541253534708,180789044280397931634582743388680098806,289791906767859638938543304787067802616,24014897915335315691232747059418106,24014917721167018437698118224188411,348267877318712142683245419468543038461,22480545126190549469717367953660914575718749183]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 14404476933498462092012746681868401132443893796141208173909837363593361063690118243641401980577357279895827832501233996431406188366265729779450693435551401292297466948881870169770479871969363321703166951516740228907663442155056652763332016063171145572642637367264643881890052287004094632855571582350036436295356968765030413471755256866057839926790510989513261894001434677883527280180222009224219552599120524912670063483659905848360514530522890272289372667420524033545369406053914132027690738231180215322725281207540476219253649681777768680367356158178936403242370189806475795883444207520670238612082932058174302235867945650309009728157836966278580853907795236326805894229658858266093845257297282269022932398189604178216700053556705924782807775735757693575306984668467674718288707820210244487683899977776345485975959626761298724820207436606657719481177345275597473891660569037779229825398222740717257448532124411079596308751917215421079131995113233469832158155760874964978673278183641456641336944597988793262746289461925331654902413001400309841701878286785158008357365440225705338818043872616818586325978741932220120751387805812526923821428112610041980087670832018638252913545674052488907982664485896345644435384363069622789746088938968765230127298443304553776419664560420365121312986525968322268519881958989863443109332172914369293822840388900606836375560826115351101870563596899906675559375631921861111143763315249068719105977943656266455652276830767735581287998816856614425906794807614982751359178802830770957210963679980197227815249998961783422563519967822406970407050816701195087129909140187972123070828150129300423632999048942646604787162885777912754524304743787373851815950539974994449379890727695055409403456735274839177782040970608868348501942086340295631928354058298853207178239607581309062505246724245333220474566746998628177460143551119108508616131321476509760392783308795636766884919779664405375521620019420696690876810054919452827091972170822912672926591157189210474930946646712729318785711725155476897945966909006172970886490279378088658742164440012684056315243000018728530506535697943508074471247205164499452944746301245998335628877410587581381208144566471624378244058275554753041640590950104913959748540690238017846925705597409750877857814766195283724732292549716900111814352056985681095855970056185557172396568671220949014402227506263336365936613978159615713186588429936006028444784198282168059674076212977296720635255554223655735226738491257660162597975384199236582905038080620535600067381662069941193353158308811745515810498926934210415194672816376580416333810234100096123818138605761248655962262008054813683915421877911447144197968772045304301929231142060543203890022496738766578264388481508390700432962605711726607973479120207984213655562970012011794248848516215193020433966216532959289378248225973328525445800487795712061414128742446408060021047165753521299329629863961663279952297530294334659075757595787683277115720458803512600104926404988988121249892213636463351295278833770750957540418880116310512318208688168370590079690706129674617574026983109164141467592350136577985230993300908615676149074858854093409662237436890492969527079357665503411345698922509783201582075013845042333680265881939579513296206603691935629893624745885694794704534620226093957543273995257381594)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [334986226650931677965451300632585311233,34401432944848993723449451261203458,206045106079863439670147300489048036355,4199393661761154389335370634247,25962128092829455029901055595910333,233962301564917944991317048532981879999,4199393671353677495840957207747,334986226650931677965757552016664302788,15482428914763437187724944419599433641261827884675460236693236412340090656833977554120,25962752021862366931282220647486668,22068687851210498055109441380160719,36997412994932974555168432090944722,2700651025271695116663889076865795320354003,119761857262778016177175566640988564419562611705720476713641310806030369847873708220697195180261119192,233962301555048275485498986883753481433,28559851261621995177147189905331419,2700651024622628290324645054591385770300641,40891873363221060489669272447751395,24014927624687332720740317417149669,334986145461862468295644954169500767464,2341300881777161219535163002560616954565867,2896650335486922270927977336381814061733101,2700650360657697179471860376453654129317103,25962722349988821143202841154589937,26611551471292030678585444024489205,29208918073457376189238369511019769,354244615838900884223001227105633670394,334986226650931677965757481639330190592,34401264547527393171484336630306049,28559851265248772599962280142050563,351586728002387962581041538487933834501,334986226591506929155026502343768937734,25962128094038233131441306458690825,180786691055414826935007816193742738701,42269383506330724898931301593289998,26936109651121710621469832621757720,30923261423433384296334096602241292944368269188294503536360813453335860505,343610791803286033674377261040223229218,359054658098656165780100390,27422946905149826026989546490664232,36835133924361464179372770690438442,4199373111055454801342875604269,24016086405474351366305971874010415,3169281252668745956693143196976,3774812185477708043986095776640782828500269063769789422531002174281010,5229169955971864506967905408307,5397655544949697129464526443828,5348137943378281918468561474869,5556111869978225804651614344502,28559851265248772473837299709252920,28559851265248772509870494774727993,25962752094399687139728229582411066,24015403025097441167866622859056444,34401432944849288853340232105465149,4575714142308980675212971578686,18174980293139174060225129935279423,22124647872710854139793449264175849703808079168,35374988619123491063346348387079489,22124647882680307497095562130999490022926095682,181245115454917082018488752111769658049402578048323,8511559391529029446506328286792391292937228323988506365027578912047323268597454608641365019465029,18057492946358932413520340850933538366869437625529050167115242179331188990289186301583863816656198,1484762177746926299468461386946955825161184173786305864,1287202963437332084736957993318950218541094544068842825,2371689787709858399410035077214857545863172921812506348512556264350913147460392266,447606166683197760683615782468577704922341420401486074406953391435,5729408318846129429100551700994181497033107268920588327829427069130060,26773830569670458164952863059580239,8762595218031459423623622881809744,3169281252668782003083959244113,22124647872710854139794658189995464332982785362,148882947635668981759283570358504166739,233962301257901561250759077438902244696,16855482831515431532707228956008309320352509258731441836250482649580195274511206964511995379848544,251166266672543161104727206404736869127054292701572606087648807709905892502430846184068455,253323357580766284155568919365560671751257553240259811055502509158553211802991,43242770778445114142980012639425904,154937996649304294823732040184644721864048277296500,3950130454232261236100881976703347626455767733286530665880388105453995939602830710,2700651025758552178941706838402279394415993,102285481338,34401264526974473574346326309705084,1481004571746467187767210688394810408146301,26936278024267008336379222115620222,4516285765540217175348414256512,24015403004543193477223899436586370,180781498273247526571234090485746472323,276497598063937933736694939458871334279,329668097535028352202810854116779627913,4516285765835365080527230211467,36997412993724048735553802916238732,329669314667782341887047864394165261709,3496097431895658550305350358414,334986226650931677965757549813882951056,334986226591489999765774803113902609809,329669314667782341738987399898625217938,18724988895084702548195325285623770160184064314951844575418319886433176182815319688831541900744084,334986145461851585159093107324897465750,334986226650931676194527776991533077911,301058098604288299313403288,30923261423433384296334096602241292938385931871264154932098660366115116442,73348596419514594497948,68704889768535201986064597818635665707381624148831894268646813,1643333277851200350167818181110087466559919368892454303,334986226650931677817625082695322965409,2357306247030429951114795390372,2357312293725581489278889858471,40288013329350044784040,281815159004983350592168292084633474478,2024940592534208243518957169956301352577624155928748589526065135211558662063522473103699482032,2297891170954439507351533884854,18724300369961144035555207140181516308627459463356919070878508215312540580538006481264455271323066,353589089083546430226425327349546456507,334986226591490000060922708293792306620,253323357580766284155568919365560671745813036018660940577936600802191552550336,2297891166231496493352251135425,147926982216576353463825542815955371472910650413338264773438730127557529143210446228857036963994146244,290413011164594128002181500501156017230068895218375628277669357645375069066700,47371563053654512604623,3683345480629484756404789250696972669197007387631841555146790621561763742354511317,133426550230,211377857903081328991449902185798209136895954143379959368907296222600347254528689159804378,388068877769407265973048796,147921341818767145885615436344657056203696363559970871487216769171419396246368263874165380130549011933,2700651025758472939902402098495965078394334,388071239078751689385285089,35569520371000612754914,30923261423433384296334096602241292938386580947985553042504242693740336613,25963316598693233331240444017284582,281815158925743098524559968990955738599,281815158925745516376199193853140669928,334986226591490000060922706094232180201,180786690877116401986188172019386979820,107066489577450831630405440836474270603173593462468647604819438,25111423198109535113332885581654124277511383157483258131879411,4496472679249391230081975817716,552514816676287322310940149,3248457433439234608620227499510,43242939167307185742983270360061431,40891873363216485354799449295820280,25962128094038233131441308874839545,34401264547526065005911029542262266,265862475855098636584342330034737354235,3774812185477708043986095776640782829392813939456042667957798517839356,18323802800725973395106140570274725287139452365415046676513437913845874381954136378135149880022525,150108592543547174052709517122622308312443417430972056806603561558649427335392723853968461444364113406,147926982216572374331580891472629557150822794953609165248871773719112667833585536057963783926089520639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 177034735177411594984469799576182430227619927948031496641244473301804702835498385185323192836154352066615127539679548770394326013555531355787887409832321950984127333600799840291167947391911316822786130811905071325193023313632470984111498039465698295417045639625723535499679186853999702486050364027379910690866397661680159002216318894887510279173954778109207837113423440199071757116638848623730375932536271002501228203370820292389688396386089360438907708993579740825118272906594499022420358864468067672947021668970844317932770683693201819032006924146075626097842530667360760587729357880987488049875945223092635156911606775055104968267673166596570456171822515467716344438976733240490459432879007016581349292814813545093857866956361479885921149196500993794036142166904246458466902613725497887036320745364019444205646846665144591982947886234017381694923774026862628634153490769536669216710017013335346527738748106908456987087968393201501887700661680455578392180752191063420066139687798016426920368522790771290359590494625625009306502061560559876513389982474962239666826843432331006912701155384363930732727938937452262031513655253463046011285074056147359897590078901128329302369861317096554992670586953472887906466617141137604042511172484064165993581778786671931523558037973664069893246245327003265102524680855772607728287566281946467376377402343692904815800567198159578806621541870869262811138900411159866660910119258611679533494987348497867644040538049067354021982332862153771016532212388669647298577758835641385418597243402609888891730000990127579051884741189626393450231118572691432586486071545737166063241992654257420495090692825100794701019317374415820894453704765240370365975692946328328581786152223957234157777453221033634701447397197482294614624453727277333809390219708608829021171270193253074896755635953997833570403984285148990341106479912074509460712315536393858321118771971151654472486150040398398270130283013281511113889847300417361572741262164444001250874979715852948223536405829586722054562943414920403618592600007724744613268069699361685878585507472283069090703516671183401755129615094622738473702217082654930537442298551560604890548804187657395489471498599365732901131322529880330721697247855115712574292484052959658188197164813320157213819488610223075741290896262414395412853058976622826839199224495500092092697587135376710483095246304019290004409837429069761861558629558969367471788972051893112876505276953439127769015198913916744608578732056691268174441347759887931958344362982421895719173114189778991365854070355966480157740599937637769661098597565991602797291447896340100601289241155579776635576807900751445407467892997546278860654914042504367505841868284074563025664700488194575788623086941956449576646738519747536366664870858209394603715438938761922509669679682061556535214835322740409272817277197556706138826159077825635092226953956703044362967842965492268888919810843464571033472771314578410605052134752089041391797031319485790065795026391854750830591020457444952001757233294377918959362456028862068745271406594672291408445260947463629035259752432158745417057392000417766326990420366606550289529290396949881246368601115572810206391577849545285935655141349015379839248624514780892084384257189358151059165979251866261986892349545140043039652176490137190440367766628959559251914223542729597407994623075050934696899022275650065955256625146618037361911257460020130694695352639286948458512159522264938724273929994812170128808547429036020634162212801895719521843242246384258023794730797504521022701969528051823222338591474436850074490715956609605241809069371298502406339305212857549988)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [18057492946359418147439641457025800534841086698840656587260945473231477953159554564266424974448128,5278679097571677947133996209667,18056804421236223885224057500379858671847679594433611908241454518830519789414532267562005152404996,426761587546799704031467014,220665883629064880959728941110247462408,194748884720298308927348689736665649560902680286730,8762912169371864912962428359251468,16588313334040233930919963994496802065359792689614628056474832742211642433576363292392395625207314,1861977714427449359333898543415038345019294996890145240125946821739718461921895844747508979223,44542469366282470133262180394636824,18323802800725973372866823204222653907148319922257774496573394678644026078376892071967352322790937,36541956938209240966662420811063165305217582470682,22068044119972070678404813124015647,34888101768912445249696905690584610,26936278010966315509361283783071267,26286993318060046824709805784012325,148883677881642875733683170053094413862,449627133865903900928318979376036073086370443666776132982140919483918311233063,180786691055414826492213900832823350827,1287202963437326636231403270948787185835954454936426030,3288099321908715335158465959535,127896201647346867409199607614884408111261188232817,3774812185477708043986095776640782829311684310714318462877520930805465,6253303239024813973055863010579060789179573858546207430409,13732668690003615864693781575792508071997690160757914474251,3248459852176353591022632310544,30830530399282434243902862874023698,3008972352911355219448370720035805299627772793485482004146284065268270780044547859,3763492480381030438511077398296,334986226650931677818183599426451019551,68704889768535201986064597818635665702545920870373377569822497,26936753373896624423361110571652899,26936753373896624423361109497648933,233962301535207383605547890398465103654,329669233478722805394613746869342836519,180786690857339587454825707719830837032,334986145461862468295627003542128826155,25963197756447100751516811624716077,1287211732447286754534100815122849225521768033678694191,116933601584033242607243033996187017525720796600113,4599946616457833355327294382915128334534070626013567524751399608115206665808491634168874397801327706567164645712868677428,40242836246230291163457577316521782,2700651025758472938690081951870983779817271,112498021908509621475820009055347863115289884623480265897678650,206045106079863439670147307086117803835,220665883688493256400344882080453662524,26936109651121710567420040023545663,150114232941355386255931140811449327247963529891754995006330356997607084257077546326777011353242572610,265862394982954168886102676221156923203,233962301257905187880734042928320616261,181245115449477881303185212725553022899297581438791,34401432955729621229871894677821256,2608810269265688781118967317744457423132746733817864549264316566679858344934610761,44285042350819915788816773283608373901243076182097371438383645655238186827,26611551472499923282298785941788495,362783066937916750142330294725055564244046702543909763995407324964677470918481,233962301564917945138836955728106526563,1269252068551100783196012873197446002658504953189996388,180786690887019920381739585985157633895,3268310416200443119517873313641,43242859928264339102089824987944823,233962301535207383457973920207743784824,30830500654868174100515509490849661,225985960004830868458990729612585244634,148890249897366526780597978260233295837,9991414490778655137445591389920628992648189922,353595011656118440685056017081438377955,2700650360657697224210527417536525614094310,571203542291069000994680675471502322414572371920125782513268931830408050703045052866474575926725659695079,69726994908577758910483480892517373341622603994155979310701773905078864323303601859967570060221978600,571203542291069000994680675471502322414572371920003117016196938164678165985398427845448415727877269592042,571203542291069000994680675471502322414572371920003117016196848967141889733660684158617884937737923041260,69726994908577758910483480892517373341622603994155979310701817467203356184456628748345239235312326637,5871983655189387763480416486295382625354453774632629372793978736971248064153775723360302301025601066031486958,571203542291069000994680675471502322414572371920003117016196982766168563046644710916884961024600013117423,571203542291069000994680675471502322414572371920125782513268931830408050703045048030033391676462754535408,571203542291069000994680675471502322414572371920101262584615077608674317150610647919536676100770722060273,296517979737453416183015498485957418840777801181240080801655575720874665714954892539518393437233369193492647122849782989880137715,8511596058175995960752378038637374675491040526628540709899669699175820494572796341156346157176821,571203542291069000994680675471502322414572371920125794493929139117375465972641148589613779015157265045494,5376638963953921834823885861340698317832929369396145694335101653486844964620235626229598025650084110090128886573975050232,69726994908577758910483480892517373341622603994155979310701817467204005261184071488029047489998985210,334986226650931677965757479436548839419,419652076618472732714511913579987460260722263650061527977384482813,329669233399480131637884917059992164351]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 41916373820370826085407917646157481121142973578691378793709635033185749816784952868537115845981089773999110753642990763663322344580403598413694943983720491074223441895321926218664586812079673884778697698957601221220030750425016582022919568624401755963482734053049092211186632291565096135983717857294641083335451836907432757247280278076707566840785746204496701692326166400945203090056895142541639857609388498585099735369670731351168201862786792918239289214614322538874913225873037586357849132838741092956425476120930272939728236114891527133853272634404053336142360362693182882479291009176481508545231121120927478951415342257518501608616398142985296274237646526011963693620901106573093293092456546190788709712629284602382979525930621716077576865660220253308616424858054093120376293545101220418198418970390823431541551723973002589394792732722195441506086252096839233354623909365490404905048922555653570620703023103288547776132510357050392165838913505158622263409589286332474154797687904104474067981214913748760434118269743106911975450609307983819962648537932074185221146350551893720754653818259222193005861903609273867028688183043062571681336637441172999555877908292734688141478333734470985194786675013716296172872670716807162802287789270969825652505417649078730779772402966588297473498938906461305882553976998865780396187739484217481223696565297887434954925710123624023022472942113370776405797891631286697021273725623199830873397136713905013715694749824834447816122003382405019976356155637032239812631528704404530895000281540015091834925306401700444357527605048505723184317334655165322006483441599677884706664714096329042559860033888618402087314875963448019393608053631908277931341148749561365907203715765836764491878634549947625337569246139263317582136502395851630485986095424969999184766419541819592822224237877210271841859916819237496218319973628558782048704413291108574844922789089770125541339098249661400398249789127109430778089736191747394353716299949972319625047120170053384519422766841290621915512086126262144364431744527344076928400535168786969960830751061576192085115380646831052043007441473893945495386199900503435607791163110410449818984227851430599702271398146734703467867828596250998718892754603560163861843773024982730025330180101859409387919926599366711587443954191602127312693015916495570425020540990662139559920079166491220416554691936331152821342192167223150686277158763978670263136327038785820215009374868105051612191146870841807771049035002106330683912283008301665502143781797688691922229205281365163109853360955056406315866027840641263777736424702107498960500192652837279359208002598568820035048816660913209830048705736451967198319510446961789978796797554583759432228520719929995348461800138341858714941380246073136277823229630899655886125242853866582911479450264885860780865509401282964231998284435853715490051805141650282392564303657329543037459154509034749726944703019833558720230289835181245854800657749827830206534538076337083200834058241744707098684319419778395400677148761439498478904667292659880318910249501179121284767301311888431263347410108939693999499451187865913712724433977473074373483822389559386694995158070870618286980856514278049724598154465173492486376634274996705042)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1307705524235362103491457352333503247477071118604857828405319833851910,2700651025758472938690081447459029421299719,28162374137106666728158823294599508994461872186524099963015849442112182328,233962301535207383162880075824964311097,1595382863628683746732840535666752228087485845148375100,212681753366174292251022960771222509632,69726994908577758910483480892517373341622603994155979310701773905078864323296347567017978755090061378,5405888958840321751564547519949945928949461535850101458056183746140227,44285042350819915788858678555304634306469506408979496590160065059133331524,1069691426925276478632840239173,16514575528854581311466379543442788016844034250476937002605327586477126972336970668102,2015939395612131507747360784111668459087406524716422944235449006518568341889456199,2015939395612131507747360784111668459087406524716422964047325338399148850086254664,2015939395612131507747360784111668459087406524716422964047325338399148850086254665,3763492480380742175149576853578,16514575528854581311466379543442788016844034250476938381809180634790877941335249950795,2015939395612131507747360784111668459087406524716422944235449006518548549337913420,329669233478722801114410671000509651021,5159836853800137316764074809422,135287402732376730103532581219883319433986328579907067925342843592049320167712597903415375,1629755613125258642756417064192293638900496722399806915612695597974383734456191247125842499664,16514575528854581311466379543442788016844034250476938381809180635233671856698316560465,16514575528854581311466379543442788016844034250476936921475689172313401332496224163922,135287402732376730103532581219883319433986328579907067260728845699591383715809067763243091,16514575528854581311466379543442788016844034250476938381809180635233671856698316560468,135287402732376730103532581219883319433986328579907067260728845699591383715809071252805717,18174277067026858492042205942028374,227292201468194501871813787035959679252254261936029623646503859989750607740077984499898455,16514575528854581311466379543442788016844034250476936759176798261842905772121442261080,1629755613125258641854552092544171014784439483295020021464857890700412997390356689675253979225,28559851227771186676115851883583578,1108274403183630173008138905353284152803216003726598700444408574706068030813901602024459442267,135287402732376730103532581219883319433986328579907067925342843592049320167712598440417372,1303838312256803471941908773163221906392373759371128386502628582635035082006419051800669984861,4460688102808745235149595802857950492928088159,117578077415069613053823483321436087575313402486295306218578869373219556472114755996874884960251025504,117578077415069613053816067199970716339609633463364827910230579472170424274114791361924128149026117729,157130338433506683903088477199329891199830707312738,656327998529531473977525129558190712626090010912615441203015338560405879425604002701157254791416422859831815444732004,1676260545033900396875156731832351840745925584327809125,13731926387110321368124134350590634615138937980970755168359,36196042448419606467653259092524098979587133933256845800983346645614583217157579655702928885650820148228361894994349559748712,29089206581287370602913032512317205225623302080897509895333075370342829226261094186252840481009109328431002850906053260974185,247185130924585967226623952306759388165788932662911901620249842232915723769351208778602602,2236792334072994796490875521536066537611218747377855719378899378851641518227242505798132177003,1676351158135453029134208657396451941024630504339282028,1921986594145951935965295767297415696193649,34401432955731096933360189470578802,233962301564951795799655930492403619955,117294471992356142436833066579541891490221746165883,30830530399283614961624373072926845,233962301564917945138872984537205315710,26936278010966315509361283783235714,273049946076242942656367267580795232464617419693883193434247888301715758315864649257457797,1676284294747831798349486414774604047138536843971565727,1131158866746710954717550466357011224192010138347230973563840273238195023231927531685130370245604940028100,8367578918755313119977248725965524035764260511676292773534887586139328136027799469707191057887630084496955590,719027788900199089832699413114082337547516100717812685619484772306795514362420675085578652338253782423768,4327491092154296159776769585924685257309830511133096846813547510995165,211377857903081328991449913703124220240258690416672143391029569400192402457224301960501473,233962301564951795799709971500988635376,138080916350912885457218537645175842274563257353872501924707724346802980909807514678816125564043532543,334986226650931675751265480666391517442,3179086843055015857887421503747,121319355060043456867103959883122723962839407630596,233962301535207381982162336716941990187,159656241316458995078224599512140876782661211917309516374926328849408073921844429600168240,64484642329131009575378441600869376345463725261724991135684915,87771946887228847409407958168528040908996747296820027247514313593878738695449775576047555498171537858,211381864761429398145527985950197186284145850801636450465733156113390430871844314837522911,7798614322155143305966585177176578223102908770130249609059916385594847658567452248959554843601271950055414271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4421564880157488487240730743864440671674523334798436655643446120319352388569751232582883342182750759682396781840404926685418072264220743620107070565102646214031842762664187905883450752922185719697219607596799646720417976248847119745492331377683710192206117681160798687875750772525473463724969862656698568610966018302369590326181732499675736133642946826138091663582001556195234582878855954151314361514484724896698500227399021834012096658939458323654905630321718581964622475145635156779195164943382442956083085187400481336937691305143303878070490780804783585252812237263752519433772321967036715181163282357945875528703712574174483068303549287977199198380145748712423059821571034348289580519665095985111910216382943531656190713693345262256524154654350071681007980522744964316436194835015976469573234073237527870597663147715508073511001474142728417890538011924455689867861363643720540923026096061561009580065693028445379616273329078822946051767448671877996644023393935782219225243235545373142370191243072879461829253164973458654167216470119100443552970663746263414003607966160167256679778156767286979189403545481601232945416829618159841835288528615599481183258787845749808931188813611194848762332566955016995445868539500801855463400028881755596475064806032206636561666651942338367456864217019852561504789908649815195043484151219905471005200938336580604110630725438418247003871611835052201384505522753650220166880053504108911721500961606317280717072049108905321021181824372955734176393959175486972363499595200173263185627663008897807783581230563338147228049765436206056699735870117660411089406272975534812396230072994998569534670130265715699714921240231414803855765576249193602647155780752617467213561156633790158046129494633778215563583935749836489519670389983115710735391818051085273926211107802123017900331952464343007206386558388599617310577672866293094549210287461485356929563963373057902166007485857058387124254816105285822900822775850931337470518450970454395533249125147713493123928836819082829279417701507700611406427278120125051155279886020300303805804804216295662066158982888203646698257083485147098322498344967247222686490438633875581164050239516328831777858583831855868184592978162280191259526577072848554157470531396083229573100316308481770233161495000716704390145512429433054113802650245055747635141406065648118519474038457822298375417592295659784295775347365697896588002791124908076581871298087092924999716537799436253003914406304470444932017573059683427509606556202198283536194339643699374762821666057557896746694644445133595625467217071480082163579224892022504871141753131365020721801292455602587802300096107267193905213473371745113532064734243572037884431813194194240010331596287608139534058894016194044974207590700765044664839398590698546703168776372047164398445233043902992839323551317581656527552205984958957084183954867453773827204777217808907182309448888682722543905700001692241452599758381877730269956592251189387977979032372277204772367640907234588923992450386287334352170505633664069677169552840441988006626413871187009477633324810478684022)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [34401264526974473646414918148332246,30173966177317622952468744178071214375706656819203112909564088987145020013499451972333,1631424597224032663705731253326396390288455329634228975,204621336309722945621448038459299403909772506569463,233962301564951795799655928293380365069,571203542291081248575116557256973054703989798458707654601117184129913134775712660074268502981212521995171,571203542291081248575116557256973054703989798458707654601117184129913134613413769163798007420837739731876,69726994908579253976454657868282843591795629694666461743300437515858536959921025679237714903939783589,38332820835930419923577690825106417779794280331363290873244110821659824892385667478660888838425293786460790561703,69726994908579253976454657868282843591795027043851024924595690920740392575898039453762203996733414312,571203542291081248575116557256973054703989798458707654601117184129913134613403865643483724378638546738089,69726994908579253976454657868282843591795027043851024924595799819073986577011758906545123641048275882,7239165332206565257590941856219805007110485011805110939551662491147179,7131325545537962698412273795871726484415936434114948649627248050150316,7077405652203661418822939765697687223068662145269867504665040829651885,7185245438872263978001607826045765745763210722960029794589455270648750,6969565865535058859644271705349608700374113567579705214740626388655023,4679299418448537588327354837049123264135043985762120467940276292992671692084874640907601294599249450728790960,69726994908579253976454657868282843591795629694666461743300437515858536900490232386982544675384171441,10928682876143060795030637913372410897005190066,69726994908579253976454657868282843591795027043851024924595690920740960483364523258599034902714358707,126832057669742074128573097935170988680342591397096107999612592881821223469482221884251060,58861530635241586507789171310966912989292222311832550271161739335008623541,571203542291081248575116557256973054703984861543227596182287900022709948279751889931089421523547435670454,69726994908579253976454657868282843591795027043851024924595690920740960513075083611152351141587688375,40888108580345337368688405583745828095821452499509995395852818124454247332963457414691104283837122656105455000504,69726994908579253976454657868282843591795629694666461743300437515858536900486603690972225338041539513,69726994908579253976454657868282843591795629694666461743300437515858536870776044076378763831575419834,571203542291081248575116557256973054703989798458707654601117184129913134288885310776131177980853351455675,571203542291081248575116557256973054703984861543227596182287900022707954681216456071996102499662292949948,571203542291081248575116557256973054703989798458707654601117184129913134045427068470340960908777248365501,69726994908579253976454657868282843591795027043851024924595690920740392575898039453762203996733414334,69726994908579253976454657868282843591795027043851024924595799819073986468064571050142896989315111871,69726994908579253976454657868282843591795027043851024924595799819073986577011758906545123641048275904,4679299418448537588327354837049123264135043985762120467925305400613817104734141524581588337853776668322274241,314022468287942000013948443239271774452074744474528078834620361868867530703727065105069297250325140945730668719086530,58419818869046990425393346935781183360337623007103336808886671199845850051,571203542291081248575116557256973054703984861543227596182287900022708619214005478324115598065865972620228,571203542291081248575116557256973054703984861543227596182287900022708619214005478325443853715563654257605,69726994908579253976543597048988076552042346399564104559684299444775216088075151570331552844219521990,15482428914763436783273083244039427325488781146472488638807297555791256181681372109767,1889944935884208591708140044438401905840055170318824963304939212278031976916687816,126832057669742074128613551021819741809666693306628187911741664362745988363992777579666377,58861530635241586507789171310966912989292222311832551304197421861252996042,4679299418448537588327354837049123264135043985762120467925306131632255604262814800916535801737310992345439179,69726994908579253976454657868282843591795629694666461743300491975659725849080790644146257715578117068,371894766299308827985807022715970657481777817148105598301580476510061188436427071712652518621049537969895971823393741,296514674205431699280696124852237237190289841605270101272361314286215098124336456321629254002894923959428011031075415140262321102,29089206581287370602913032512317205225623302080897509895333078663159945336877258579213510330481902206814528335749164757523407,7171765467547778204883588943352656493419522165055990712776809693420496,38332820835930419923577690825106417779794280331363290873366743391464992664550161446285017929329713262770796993489,38332820835930419923577690825106417779794280331363290873366743392560985066295752898269416851437698338209199659986,3950130454232261236095458438180380272655231359107150326211998119334271674109500371,8511555308998877767772330543390082215229153454517632638711553838685183266075328900373361023097812,4679299418448537588327354837049123264135043985762120467925302476986039900960593375031592343056095830729661397,571203542291081248575116557256973054703989798458707654601117184129913134045427068470340960908777248365526,80118163882999447507022110541771327224864503285231377099977458319996224365970485507240692280562236476089817996247,66895049395519494988544379433152119493476990779658979730627544,8141538270703694170221103742613520822629327571922811919321,571203542291069000994680675471502322414572371920125782513269288691337205185042131209890772328234354842587,281816538773337057115110561193148193756,281816538684205373991343146058984627165,329669314667792014031366332639757212639,34402938279937059983840900493548512,571203542291069000994680675471502322414572371920125782513268931830407386089047155572096939772933151235041,13384332785132647569291454690185404395615631929310237087604704874417204855746108183425717740084195,44997404164303305083321460570770432514618328326669479685757924,7358152840393016680572039032884074628870058620654235843200808723013900092515716776857717495764243349728500735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 84344659619099242875439033128602425270696877229029755508047136922173454632378808309807727637126615601123675620883394755293219913628241974326706000328292654713463901656321813833840174367759873556212826254102178779567747864126956869208068530744413800000617180057643035607318965559041352963367263300064304690407314489331724906787172352608058946581226733883084068803352628624320220481658725449304509498739704379824038726170077138030694858509188448821529298820040386038605762147306681566192881329631261795225144998607439790889636368531401815978788396225916881330147252749548756728853636854170141200117033161202748699803251957817736573630045411258068846621688644283334161653608179562676413944180634212635114138772526261270303334147194491680782533995620287234423665684804954489048498098332605568075407718472327825882768161456506908682236703991814607182667998718646143300617839437316113263887817283784573137399064907524370906507094977630326494654022411148102784810008084153577311257014767337074716420605074630203000630034557428738836405896424591735253639428909610458279684526108460284394414940495879459618255614443361628819156865360112697458267745560730842317846934762604654594284352333020748219951639428879805828676057460513971773069830646488247013678661891514100289948880575505030888766698007534819509681869614669034833606718042893906863182263617339926014287356382247100293361678632386570531906288273743507439536645472621277645138919450046225530649013915133869587326478461149613348483512441686901429618984679728380875703467538845910602807959011936332309931813844844996422733191176773838812075239512069706862518466568904166482994764496310580606955988814898368725487079925473665681546010462007378811354805655288293153235779333105235616798984541526363358023737022282071011390310555970694590395223677101714618333867086373106755974966356864727109131658647054744300672317959080935820273051059824388621233222139584768482109859397594857727712377724712435235813929730984486196724619635502712687877596653917428542916156349635906217055160917909168525571634472228681766021907600765351724297220622233503888002372127647180865255265217767940409650687977318002979372063602271768303692716519540729995486627849328967494411369970489466724510089651466261272372301113771439524876622658942279104961854765349566197425485554813472302883276407712023392837276720146273363413849728794266949539251257574534460807632244071069595969525388909876127486326034921197035374448063146881479613475197513348208159209889636046327926527166430288195831878874588051007618783140218465818980085927564493783000656560194303937078598768939669913132708777527058230175402680718629478261195168793773059813068033708628347534301914443958207636919997764727193331839076048211300300416883874672292926601721374408906690706598052619177853534596825756881321515783421875869326968843192706768632565490144286029863345563909471290229123384115729668742909403598267914548964949812605919332225403608343543207597870687923499924240685126251242434488505942450869024997740717267552860577338964725856437720607090149727729162151804)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [571203542291081248575116557256973054703989798458707654601117184129913134045417164950026677866578055371894,126832057669742074128613551021819888926242903584823740917005175537522639463593525408537736,1272184572344652358050201949282953911471453354845805726,314022468287942000013948443239271774452074744474528078833615731331109362593442614844953858980381415228837067315322016,2387030105122709719901128137946,571203542291081248575116557256973054703984861543227596182288792117854098525777001693829139548595523001687,571203542291081248575116557256973054703989798458707654601117184129913134207656619021837914376439576239449,8511596058176178463952541701284549501793411343975831022837745484688638339341347995276762824154527,4679299418448537588327354837049123265570688109026171100238473192402370031036980200580801880954475360368565664,38332820835930419923720290804391195922467075699377439262458024435476501614060206223142152244604301091156825054625,571203542291081248575116557256973054879234388308858776884579247119429935429289145863494631090591621029282,571203542291081248575116557256973054879234388308858776884579247211986739231814134203249060330140485131683,69726994908579253976454657868282843613187791541608737412668365124889370527477116780588043304777653668,571203542291081248575116557256973054879234388308858776884579247113985417558583856725797173389792850845093,4679299418448537588327354837049123265570688109026171100238473192357768540639918954297730444409178637356604838,571203542291081248575116557256973054879234388308858776884579247211986739231814134203249060330140485131687,69726994908579253976454657868282843613187791541608737412668365126218923041818109522153673138133638568,4679299418448537588327354837049123265570688109026171100238473192357768540639918954297730444535292620257205673,571203542291081248575116557256973054703984861543227596182287989291026950206250761667383166252842657881514,69726994908579253976454657868282843613187791541608737412668365126218923041818109522153673138133638571,571203542291081248575116557256973054879234388308858776884579247103093723361122256063223378353249943920044,69726994908579253976454657868282843613187791541608737412668365124889370527477115452332393607096016302,1952132100338686417367357792370496403644792993300601366909676368816145992958673839661172343761587295771162077318426623781569908809135,4679299418448537588327354837049123265570688109026171100238473192402370031036980200580801880954475360100130224,4679299418448537588327354837049123265570688109026171100238473192402370031036980200580801880954479759488818609,308697191981911122353110750353845740914538135997035814424168851688706808165555641606994506189282323380004820758146957153463803314,314022468287942000015116622269573041291734453702001113965438985910765557829203065684117125407276473562778280168365491,54886124739490221766316558288065884996207979563351085187113282862993907124,612000741558587685685632561845662569928948358753067979384494724926017294908507730370454787887562822139885553048460785,9119521700718815411413199117784094166389922080313088712432999334179370642198769547173588198297264318224375292,49906512098196856963784011075416882280942637883632954345895010915089438718068976683721349359359683802497154129406,38332820835930419923577690825106417791555076989142393653153572392160215294254277189160036550842700320602708876799]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 71022224921119701087054229672008548965405973285868012053944758814773128046325763460610665766779233023140051980795048688614856542480271081649558511378535140154735358552935977291327911223252726164540899495705830111779307868657328855383761641504995377212100169787686249454080936110777900329485333001496218278123083170721566058171356496897351787249001420625575697281162171492158225730433033303713199177227700314412093238056844963952704929807754120508254946647215187295522046863375358373500929371626885984316935051982482299772410963102491570815829286768454243009936310888866979871899639062646205710900124234571994957332260898266561120270233868382942402852892303420081172334129030475438351920821332597034450949115872507879224859060397408619241116868780875795719843857393262955892899573111078319668339611809375847992956975925557182036983282974809988714476149081496654200265055127022777375860192206288275704504346960989355515476447123747458665138082983126743404734234055259570218757850203241975968016464219148003327898858987079430751187907262528792952514624449191989987960632697545344709824278958414034489082579922237821681350519933652998287015078584861323175627269734774321940541863029085222934443306317700943360326566888467417458333105665255894923721418264811136306500986399210505420393589584664992751989077426850159315241090016211657465902277607608811919053441263457117526130234236546214257584054986011750571868179730347163928911538269633352481532681853814723929630129363737452176659017113195341868102901289560884745824836989760857718723380668496693025473365191530942259415082980913106612065711959709269910699608671608036650404829532774855998958895791044429558642804049949838196090908335194343618101012617165215281442641788690737301273071094596036322595535430404256136514331921030947132734936471329315053039702524542753838092645849780868105145409064208858859672673414669210741657285957673525199819644752153889875141702730434124257304433637064052131664668972534450435808402788637924069275597184806963949151093180277044583937279844273392856411164812869179582602891510913078092819128523292276270407722591782686352955098758884425587299056965531040786870129391702940121903365468802839568328655632641218982988038752870415486141686471860074018559659717335432774242831602654740593267045099542736869165890634314204496917484770145378079297782082646614993380971061494139761054774579140335104701726220293934911582104724103423658508697472206882939572036464953579618791258536705803175887292011809435214334978992983567780319451892765497228477640899193905478383940025652961192165004948981155304236516369937045301337898099908358887509491275845411185920614668203341964410674528732365582974832919601677238617889651146177382282509617494914480343397360207149321377229466912502848980895554427152779899107952293324998031883713315150099422863932389727611525594667751190315271263528745391606882978433946399625151477828703401681843568258404184787293668027925533)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4679299418448537588327354837049123264135043985762120467925306131632255604262814800916537129992976085874220563,3288119874385482498208415915637,571203542291069000994680675471502322414572371920101262584615434469603472200515195165199644372803258523310,2024940593141358971299314849785123604433555751079738310855135166766422661671843353612678963109,4516296646315189452987548868520,55769548271879413931129160222660768942093135638277339948390292276693180331,571203542558136669054432295121437000007469660427619055953803566625823621279010316071965625354629293383597,69726994941178792305619367901770852235682469517664395193293025890370852933987937427692869101279092684,287035792668948325071244798342476577871016107179141510573190348353797019793170097352915656813124898085056053215778822120638881791]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17954608708305548520859663470630244763803436441955661351398529584981469992541544170501859598842512021492150867463871184682241026099184664936355617693864931314497221883277564756942869513638477850939751103133434838391495791939824427337701922480237110626356492497359238323266906121156122276088061343408096557721568793799507113723604764153986973800984303408968355354275577429319514025966142844804691123819293974749623506402133525830255751788227098595026157119092388508407684659613721422560932354888111647350526070928676552796105063930659322379716719973222468107182658666221725851369884145592097250401442782161646184266336171183174025246116277067941322377371217348936773809176455088929470073889856633017268962284290232196553292479458651117954209599690032182068571391472289200866772285912002084335647813815459202178548980449386870328514550853836156219448184494480164600191120618415014356772353384167401672652883110809553594258958793604492558610440094062438658745656731668912101373612848728301759807116053576631504619336965162263384676186204396565768547618127365728359464941562933561874942787078825310480527215029934509725858266920522157209692218880165117332821549928319064726361437946054872818860925339935598913861236488438967968151019218539676837889898445742753374261071659321539025868098677027869340834012941736300102913932687646740832132950724418497727174786477669673331317412789447099568610714799097222284142982739515541536372984494676085945154714710840047294826190805005112543450769907994150486826834987200946570314315787257244722718209005108413378160761738378099464134894372046999852217510934406353897331873969855654506554440142844585085058112277484503572133389306860477535341508066122032014688212302911297842664120018759226323665785559449470872380752873816970734493055721961427273846552294880841882861169420332436187823266760964719010999776030156279140947415931750803258426349609184320281339697868987349807786216903083881768052625328242636275165384610830231776474922598194518541518691516892504081398795688642209599228153494032619841511609080456143234545711188219029893889659154684806675897235063152730658640861022406328124794811829123029491527034619078068693105454888719838182240476338914057508688107873467811700700110523775430115526655467271584705203828507412837247229696257446036217530407374099017875459715001743465377366387499090102559456727675535091257662848629172759401428166668408022401862474841065221462639095768827420720007347364241991274179819562713772955499039900419070982742673807792404611486994788409281754521790461219605073309175618582875723056457616262689565971118547558480645156377867480709016213373166804496925767322208977426656193830157547171083340013657438198889436239878684547772225578603629269365925983116780983676484142485238771230589618539864468610794427867113690564152117730546258837164829757097612702260092240582152482350756879139200)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [571203542291081248575116557256973054879234388308858776884579247119429935429289145863494631086193574518790,8511596062155614295119547991217691523158345335209497613414970224857423824278247367730259669656003,14185327923602988850189587830106836098890709314667418162671500019639717759719790929447468931326404,573444380992426462627723346448557190069961475773834162530247847467061765716361572112577956387441355104709,571203542291117919204555189962101559422152284677500093265900427814847495944999861146329491226955392065991,63734730825569187376732292209990533969812495222794584674997142014667932827395944834496286416290198965716638605768,63734730825569187376732292209990526559118784034558077566454101458641830218116926233500187891004822459276341649865,4697656369090224592450999565292248783850121861769287805621216201290147338124607479203389569802716864682500554,63734749182519828429545973012485583838138627022969019735432080499966132521880690234014845098548312487165889192395,571203542558136666567633817388954247491391007787367471513252750021188972007252667101327062365119315026380,4337686864567539028959369928997175042371575323886748553449636658848797150435546183434281339976210367867190189087875244493,573444380992426461135450072958228315022979962888195806010550736859889257740786928425373190822565297365454,573444380992426458151510654493175750764926544989961258194916469600270485518540611017125066504735922692560,69726994941178792305619367904862888518937976395714755153623307332330297027809115685550642160761676241,573444380992426459146157127319084507099989686526427419511071044480679368422519889007357267782121314951634,571203542291089398214088081321882669413254769921461280169530363370248864793931863178448436445186457969107,1708137167256054706024356834327512433471901951892689406234205499776901610260050083665050021881853207829815983245767302193679857459676,4679299418448537588327354837049123264135043985762120467925303208272092776089606328716931683898450481067958753,8511596058176178463947113947101550305132931454053548777157123454076257281885820324119606926090722,38332820835933154087315862943857804472849536397906578704359665385478245197549486165983094812348079411420308021731,571203542291081248575116557256973054879234388308858776884579247113985417558554141329151045820072809570791,75759268849373400854395980039398237992491726114881582285323008585156842293804685100751913804672627775852284846569,308705208102589945839604545077642741525256384285964990771480869329812933039980136125554930888842440693200391010431093485693149679,4679299418448837973751863351020720996652872586853483206262112718962634488558919319511119757111420485885862384,627198254470876497764396593429498305439871071305125103103541645340802782849917217797372728067772790186485,4697656369090224592450004918819429210565811097272994163941015288988552642689726551249603250808691797931434486,8511596058176178463929021433158219649597998487645941291555050018972181603396419440332796877447675,126832057669742074128573097935170988650404095151940741212822787446013688252420541651198461,308697191981911122353110750353845740914538135997035814424168919095155494271439952443152100468588409492796820572112479365883863550,1807663017704128976095422324871845755593215]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 724971106043233927113674428141195949382510665725769813715874761618582986065358500977940691436328956389506517560827497729211279015247047872460780594400295536004678237776217268284727866807451017336569268406172501176918309690824212928006622285939461387384879039621181339863028088801941313822816819209020487370656284844836522615676933254487059483918641610780120859617622759299782795048973911637681073768004115528753174429571807956362876413772448556767318180486629401185666189996482217769899854238447973490530113217863440935531339250611246831369147288852799514921778226508569715958837944246548675920808231677985252532545875562016138295024032325123915447696188366182428804514918338199794400068284994513972095425842051729297234624101440989136559620017605958960187476844164932903237367924820207298453306189151777442066380111488426732708875596847641573073060084537375248377403300004159483273125704263923594395344859519307880279227260959188159336722517492374272769589990782977668470402429482968371768432626563673895031653895736209992750489658185421769112942740857852524321275911456955986742581512207909117226924487261918463657967285504681986866942928662148831843126196040167807469413900795397154543252630071955974416940394683020636336671091455628908403160011371585878336365922655765463064855435107197547991104056875073239686409875333572367622830534639539425552334341313128161624740579110400368795978427167511532166563564103299369265154368699889034134833948072328053476391638758601908792996438283044903459337277518624897367159138742845720966685928066423037240092110600507256092187767362892594339217149723755407200428803120066534817391241276558883577859751488020501517474443050160650685653726641956930032266594738471322572607815865175852154839813682810653714644850535446749554777388373025255882381184945151891724943742116135414615234566856540640998106546476973470636900958936269405383974656087005641868921392355008184260214059721652755787552783028829891513877192155164673448323687419424477262381579308395359003427406596240911541637332062657902776391531063226696324406933214185741529515517621644768161266293430914852278902270942156954891426496646026995352711487138426488725983662145259501449811127563282187936018042995294547702973777056980209564152964068383553281958288749155072112223370854167967641348049996122591873264129353311015173327743413438269690203100714281481891256964417107253235526764034338096882206187960990548523124875044490194382203336644403067950201780464757190866756051822038822203120083729471100840931647749753741663391769541835195309082465848432256571010515153777486904118067872884481119680477884082075690008594689025234481506736014918115857314434685798438430477097581347773939056248073543924951168721702868093240655979280846493218207229610386764982884089271289330678589497949722113864846087772188973155088571488009672647153906173185116227254273015715851301852269388109323092663733604)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1039013190695334285146812466804427558061406419334575905272300406109394864853270300858842719060,4679299418448904723346735515076984252262387381909554941053655143806112606911511669251870835738933801754141536,571203542524761869131369389839441372477252357629660019045223577634321035529067185085878743153311253373796,571203542291081248575116557256973054703984861543227596182288792117854097957800208149382386382678136038248,1039013190695334285146812561174114523549275995437354698417027358471320996454490710684517639143,1039013190695334285146812466804427558061406419334575905272301947691382702187274017419527562217,571203542291081248575116616547950829959813112722402426220549990946642824257775149625220415792818056963071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 995046423581632171154713590248827084101245379629755302886046409070997704911776857396894728451931884389044599107440772616318815515120911705547475560388054943524799880123590018662682716790532419162018532044976569701545467238601614956031222385350738165636660646831595842435307391786558812097515303192908372040814520265415826926239336309926745174514655278513937479258083807545602194666849147539738284984118013992855525485664050858426040351886967890797151179312583502553404967181133112472077029572669691774554289197018320842394157217980894464770346523127600621579317821097175532287212913195850723041763702280196029125763376426146915777149072405095120100611188112193770126600522120698289222010738157848463907513801054643101473812354965862253186013375384633850296237231634581810880217504089972282252875640877569384380612926700884825865489322202386141484194190659997283864584525302022185724314033060994616434329501131719938806222166724577817032716348597333980024759179936518895951970176076240903689658803533117348483887311372197429280469599137796687722101472908488794580359439187970736135702125503717485687424008327804776751606047950975590344822912014577994292728691969407547531602893632427314818600237595855766699987429740773340657128652694402710625088696783880110945495412507880628891238373369851671569723180182147937152373705389940451108106360988959051756763176626296224266587611468897533066650675950945784639618995129908818471523705028720540009817455223545158605252358525399516735867500819235805486281555487673071861025365801064165353568252838571210273884964549850066670518471930259511119786847659416163354684112624110151419285383635919167929132623408258522091433309629875044888365326465154625680293729862340223570179197649578964352882077478711839421340132246867972067729609208752363498396573957315991893546498755164386618661592712619719221818159620006467420791225797523213369105541551787838758060189555020849876690490238368910791173647127051292051583832975500469251277652762457502116799246087337740807889632227733429480471684694171584121587644624545012004848774607272368745369583528105876700715010853441684904491971319597941134555538679084968487217654354155210466782086517076309569619530762137990187029800857600696827585795562205373810349165499749979027307351638259683481984313293288778082110294316231004248122821429412157586952518215559217231955939463282458634760199346298637237790956705145796321444331412464836379068371958519986117534897602631991230649700187592045873960430302556427520304779618080794700910039582891230743744562046313297954460364224390291166617436667777299834447634269192096272486677925700667147402242305524762581644196445466345598729230255036994232666962646573594082596240288532193444213724412177660307095566385146809841983452246938651569112209798153350270035859226991375765883839167167219785796274773939046137290586771950228844658158322358487112049984665544579218670272)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [126832664879801548479835506201712348396167775797677722811560108167649707086667666381972520]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 41 s10 9216 (Replay.Compact.unpack 41 9216 224663529993699190643988169923679642233930443147789868634569323655217366784706543970139738318208139694652111525747029593107803175438054901681720955028609074483439561020138818026802299231162683327551331103940316339204712963653422365183901)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081344093305591787022508465869876390699176986591503456899087495151747080 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9256
  rw [show get s11 9256 = 61518081344093305591787022508465869876390699176986591503456899087495151747080 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081344093305591787022508465869876390699176986591503456899087495151747080)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081344093305591787022508465869876390699176986591503456899087495151747080 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081344093305591787022508465869876390699176986591503456899087495151747080 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b16,b22,b32,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b16 b22 b32 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b112 b113 b120 b125 b127
