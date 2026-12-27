import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 39034206347267)))) (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 18143619719177) (.fork (leaf 48933166587913) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 44535522664463))) (.fork (leaf 18143082831881) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (leaf 15944596496389) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4342037) (leaf 47830836387863))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 48934106112023) (leaf 48932092846101))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 703197093815532109814848192524))) (.fork (leaf 4243741) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)))) (.fork (.fork (leaf 4325663) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 29140078338053) (leaf 32438747504683))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505643) (.fork (leaf 95111849812011) (leaf 95111044505637))) (.fork (.fork (leaf 95111044505613) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071037453)))) (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 35737416622125) (leaf 26941189365777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737953542169) (leaf 35738221977645))) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4391237) (leaf 47834058006599))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 48934106505287))) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4243789) (leaf 4342093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391245) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 4211023)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 44535523155985) (leaf 44535523123217))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391249) (.fork (leaf 50033618231379) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 4243797) (leaf 4325717)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294591041560)) (.fork (leaf 4276569) (leaf 51133398212635))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901))) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078))) (.fork (.fork (leaf 4211039) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 124801751228515))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124802288099427) (.fork (leaf 124801348558915) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264549) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410734484999266664488) (leaf 4276585))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358505) (.fork (leaf 67627146567755) (leaf 59930564993069))) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 4334095)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4391285)) (.fork (leaf 4301323) (leaf 137997233135739))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 4235779)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544))) (.fork (.fork (leaf 4227457) (leaf 4292993)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4505989))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 113809185431687)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416693764227) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 88521357615247)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538785) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4571561) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841255))) (.fork (.fork (leaf 135802505322663) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405495)) (.fork (leaf 140200686117051) (leaf 106115691372719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200551866551))) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 117111478853765) (.fork (leaf 1119166711812874212685653246020) (leaf 4506053)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4587975))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4489675) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 140203773386959) (leaf 132505178595529))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 4407767))) (.fork (leaf 4522455) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 141303956119769))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)))) (.fork (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579599) (leaf 123710025179297))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025113761) (.fork (leaf 123709622460577) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (leaf 136904835899561))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452463)))) (.fork (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 135805995344051) (leaf 136905641320661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (leaf 136905641238745))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 4465183) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 141304358969585))) (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1597507))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157))) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 10200743947) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12885426187) (leaf 12886040640))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422911560))) (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 109960827043856) (leaf 113259361976336))))) :=
  ⟨⟨⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))) (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 12080799796)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (leaf 92369177608216))))) :=
  ⟨⟨⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12885426211) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 548899) (.fork (leaf 1335363) (leaf 13825761358))) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))))) :=
  ⟨⟨⟨(jointC h 16 0 32 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 105564793733166) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 131953073193006)))) (.fork (.fork (leaf 105565196386356) (.fork (leaf 131953475846196) (leaf 13087801408))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 131954281152576))))) :=
  ⟨⟨⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 113263120072776) (leaf 131954818023496)) (.fork (leaf 131955220676686) (leaf 131955623329876))))) :=
  ⟨⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2629643))) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3481611) (leaf 3481739))) (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3940491) (leaf 4071563))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137099) (.fork (leaf 22079995920) (leaf 22885302288))) (.fork (leaf 28522446864) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 2695315) (.fork (leaf 2793619) (leaf 3580051))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 18321965080) (leaf 20335231000))))) :=
  ⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (leaf 33354350616)))) (.fork (.fork (leaf 33891221528) (.fork (leaf 34293874712) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))))) :=
  ⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695331) (.fork (leaf 3285155) (leaf 3481635))) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4071587) (leaf 4137123))) (.fork (.fork (leaf 18322096168) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 22348628008))))) :=
  ⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22482845736) (.fork (leaf 26912030760) (leaf 28925296680))) (.fork (leaf 29327949864) (.fork (leaf 30133256232) (leaf 30670127144)))) (.fork (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 19 0 38 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩,⟨(endpointC h 19 0 25 1 (by decide)),⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080241710) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484)))) (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 26912129076))) (.fork (.fork (leaf 28522741812) (leaf 30133354548)) (.fork (leaf 33354580020) (leaf 18322292800))))) :=
  ⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 29328146496)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387))) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481795)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743811))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4071491))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))) (.fork (leaf 18322358344) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 30133518408))) (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 18322407502) (leaf 21543632974))))) :=
  ⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080503886) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 33354793038)))) (.fork (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))))) :=
  ⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322473046) (.fork (leaf 26912407638) (leaf 28523020374))) (.fork (.fork (leaf 30133633110) (leaf 18322686064)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (leaf 22886088816) (.fork (leaf 26912620656) (leaf 28523233392))) (.fork (.fork (leaf 28925886576) (leaf 30133846128)) (.fork (leaf 33355071600) (leaf 33891942512))))) :=
  ⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 39034206347267)))) (.fork (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 18143619719177) (.fork (leaf 48933166587913) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 44535522664463))) (.fork (leaf 18143082831881) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))) (.fork (leaf 15944596496389) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4342037) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 48934106112023) (leaf 48932092846101))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 703197093815532109814848192524))) (.fork (leaf 4243741) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)))) (.fork (.fork (leaf 4325663) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 29140078338053) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 95111044505643) (.fork (leaf 95111849812011) (leaf 95111044505637))) (.fork (.fork (leaf 95111044505613) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071037453)))) (.fork (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 35737416622125) (leaf 26941189365777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737953542169) (leaf 35738221977645))) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4391237) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 48934106505287))) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4391241))))) (.fork (.fork (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4243789) (leaf 4342093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391245) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 4211023)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 44535523155985) (leaf 44535523123217))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440))))) (.fork (.fork (.fork (leaf 4391249) (.fork (leaf 50033618231379) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 4243797) (leaf 4325717)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294591041560)) (.fork (leaf 4276569) (leaf 51133398212635)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901))) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078))) (.fork (.fork (leaf 4211039) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124802288099427) (.fork (leaf 124801348558915) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264549) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410734484999266664488) (leaf 4276585))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358505) (.fork (leaf 67627146567755) (leaf 59930564993069))) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 4334095)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4391285)) (.fork (leaf 4301323) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 4235779)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544))) (.fork (.fork (leaf 4227457) (leaf 4292993)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4505989))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 113809185431687)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416693764227) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 88521357615247)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833))))) (.fork (.fork (.fork (leaf 4538785) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4571561) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841255))) (.fork (.fork (leaf 135802505322663) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405495)) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200551866551))) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 117111478853765) (.fork (leaf 1119166711812874212685653246020) (leaf 4506053)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4587975))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4489675) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 140203773386959) (leaf 132505178595529)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 4407767))) (.fork (leaf 4522455) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 141303956119769)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)))) (.fork (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579599) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 123710025113761) (.fork (leaf 123709622460577) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452463)))) (.fork (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 135805995344051) (leaf 136905641320661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 4465183) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 141304358969585))) (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1597507))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157))) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 10200743947) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422911560))) (.fork (.fork (leaf 13825564750) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 109960827043856) (leaf 113259361976336))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))) (.fork (leaf 10201751576) (.fork (leaf 11275493416) (leaf 12080799796)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12885426211) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 548899) (.fork (leaf 1335363) (leaf 13825761358))) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 105564793733166) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 131953073193006)))) (.fork (.fork (leaf 105565196386356) (.fork (leaf 131953475846196) (leaf 13087801408))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 131954281152576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 113263120072776) (leaf 131954818023496)) (.fork (leaf 131955220676686) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2629643))) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3481611) (leaf 3481739))) (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3940491) (leaf 4071563)))))) (.fork (.fork (.fork (.fork (leaf 4137099) (.fork (leaf 22079995920) (leaf 22885302288))) (.fork (leaf 28522446864) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 2695315) (.fork (leaf 2793619) (leaf 3580051))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 18321965080) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (leaf 33354350616)))) (.fork (.fork (leaf 33891221528) (.fork (leaf 34293874712) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695331) (.fork (leaf 3285155) (leaf 3481635))) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4071587) (leaf 4137123))) (.fork (.fork (leaf 18322096168) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 22348628008))))) (.fork (.fork (.fork (leaf 22482845736) (.fork (leaf 26912030760) (leaf 28925296680))) (.fork (leaf 29327949864) (.fork (leaf 30133256232) (leaf 30670127144)))) (.fork (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (leaf 21543370798)))))) (.fork (.fork (.fork (.fork (leaf 22080241710) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484)))) (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 26912129076))) (.fork (.fork (leaf 28522741812) (leaf 30133354548)) (.fork (leaf 33354580020) (leaf 18322292800))))) (.fork (.fork (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 29328146496)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2695235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387))) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481795)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743811))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))) (.fork (leaf 18322358344) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 30133518408))) (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 18322407502) (leaf 21543632974)))))) (.fork (.fork (.fork (.fork (leaf 22080503886) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 33354793038)))) (.fork (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 18322473046) (.fork (leaf 26912407638) (leaf 28523020374))) (.fork (.fork (leaf 30133633110) (leaf 18322686064)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (leaf 22886088816) (.fork (leaf 26912620656) (leaf 28523233392))) (.fork (.fork (leaf 28925886576) (leaf 30133846128)) (.fork (leaf 33355071600) (leaf 33891942512)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,186104251986539797038821883895200616465,22717804197570936019325552790081558,1851276983629407728684592083897777163898907,180786690887057399296261375476134842399,32886730854116157514563312765433374896712696565795,4496476306026850073976747790372,22068687851214777970012097658523688,36348613619248819020206102291976236,43567269502090665129625028923592750,3169205089899514502266808700977,34400878286054996355003299541553204,145237708853,281815159004971260743622292214492958775,147387617336,146311647296,146312695873,285803329829589708031888176537700601924,3288099320137791868688260272197,3288099321908733349556975439942,1484759985806680735895459857299617038740705919328587848,3268289863133344097525284802633,28337441763843861024843,1393966071032206892330924618769496099524685,25962752021863400093065534578921559,225985960004859882678661500509356691582,34401264525765547754731697400451214,2308641084901010426155525582032168899842201,43242750948432238402841872903016603,180786690857339584946068513693184037020,33207904783999414309023,329669314608361220000863092695000158368,8511587910530021365722227644330150609760973342707609626049167145934951686466555163424883844845740,69726928163061935027996488862352593795161893746081334510089359620786902305606268517847093065513439405,827662427258572401453511522205702636179633,281815565128544398711162796566763540659,1312278361954264338717196443522416666480824,329669314529129430118844100839923421371,44542568424457712653901311507501254,329669314529127007691781828566540882119,38133366589275718217158620500136144,40242826342711010456606833787801810,4068701554494710067138968171212924224876005655384881602388300394922518475663741140,126832543344400256786229866257960291268828233216016230193203944022648845516389457163718871,26611551472501694331934218119287000,157532341389178103803535463786845311195,126832543344400256786229866258964799194973068448432210865144264856945905746300585442021604,180786690887057403723516010550748516581,289791419692923541869961864077247123687,34401264537855543892709526683783402,4061290860783521870124571850880122675578719440336912490864986331250777052255883509,4090933635628274816153006023042346779989156556411316475259087472756802813443707126,45434994447018386152554990564086009,138791063802,138791981308,138792112381,138792636670,41944676733798531495709248820711679,41944914447302065171209562179834112,139867361537,139865788675,139866050820,145238495493,145239019782,145240330503,145236660488,4009416004805204175082099826888476016055131423236073633600098111910466953288093961,4009416004805204214574812049596230492860454487206705518175309333615231970177192202,4039058779649957121110533999050700120465568539310477617994199253416492714475917580,44218049870799285927118155486925069,140937826576,140939399441,140939923730,140940448019,42593713841115384949275560861864212,142011306261,42918232394773811676058716882440470,143085310231,143085048088,143085179162,143087014171,144158789916,147385389341,147384996126,147386044703,148457951520,148461097249,148458737954,148459786531,148459655460,4098344329339463013167402343375148329286442771459285586782401536428544236851564838,44867086978116139380684467528077607,149531693352,149534314793,149532217642,150607008043,150606221612,150606418221,150605369646,4157629879028968905224270687699596538107317003608093555570603819440595759227212079,4157629879028968944716982910407351014912640067578725440145815041145360776116310320,42269848960903835281478738002481457,42594367514562262008261894023057714,43243404621879115461828206064210227,41945350216704183943947613135671604,42594387324021037397513925176824117,42270086674409139736314939791774006,42838013952770161861408697499455799,44217594224227918884573400583508280,44866631331544772338139712624660793,26936753373896771997326899487871290,36672854840490146402280107889758523,37159692081219339868212979138924860,32291636424574613711617968346075453,3169281252668908119266956415294,3169281252668872081673844429119,3763492480381300689683561189696,3466384448821147227396076671297,4516285765982939033117443494210,4516285765982939033116906623299,3941850147122770305940413681988,3307908780684068547398021353797,3307908778618033211142551572806,2733473164185317259833700913479,3248480404358026903089242706248,3248480404358026903088705835337,3327718239459457803827758502218,3684254645279851767947855532363,5051104882929962842485103202636,3565412400770423373424913289549,4516285765982939033117445460303,4575714142308998702820923478352,3288099321908733349558586052946,3288099321908679299764377227603,3565412400770423369019350585684,4753999269073820613670764810581,4575714142308998702820921643350,4120096588261364548656664416599,4714380351523042100809141457240,3565412400770423373417397096793,3406956073380423191238183489882,4437086614293820249297305211227,3803107770711898492090389107036,3307908780684086572791647113566,3307908780684086572792722690399,3248480404358026903089244672352,3248461060364195340917863092577,3248480403177309174984658391394,3248480404357900795702069694819,4496476307207441694694159094116,281816538773338265745710202053815701861,36348613544294680262278551577203046,26936277996459205673996728802873703,26936278003712760627722096963096936,40891863459700451058748290502496617,40891863459698679883016460899717482,116933601584033242607104381085009596091044570009963,26611551472501989515868194491076973,8511596062154946510101258727719295131371228825481438289056183036500794930574078979209753582113138,32845135911364232696650477675970484518081592919568225839770964693140582883660244717942,147926982216576352917457321237696085440611103885912452703403360592089498658313686642835517776998961530,4061290861004701284099804753993231441447625358810219189941613696732086095412728188,372203474579307724337596985681841820030,38944762012252295673273344550506883,36348613544294680244246560344674692,19983809010724697684683687476414479662195315079,2874788520043643710325391624171279861748104,25962752094399687247816819930993033,2700651025758472939899007879572004011413898,36348613619248818930129712503493005,34059303969005313365975141367735162880087862710239681286787180049132941067539606409615,712440403252966455397998297409037011897371061100745111,41378641290187205579067107781087642,41378641290188386404907991969534364,334986226591506927531586890074628559261,10544838505996790911257796658915108377841251429427411423647,41378651200962698327502338215842215,26611551471292768566375994720817576,26611383109028836191610010159288746,334986226650931676194744017943636218284,34059303969005313271597225473806755293936343930275293437311491535213626472869341172142,2945653665003042088581688901435088437088687,200727544564406592507241439458740343217,26286993318060046824709804441833906,2852979875018706573924323388516237779997107,4516285765982921018718397141429,3288099320875715681430851162550,281816538684205374434173162794622652856,33573636745948881003867359997100875567275742220512258556998538432778900401568039047610,281815159004974888111430989679873495483,30830530399282434370021246505750972,334986145461851586930250754379193520574,1388517564747208818371342701224100002271679,372204042546194121397460360335843201473,36348613619248819002193903611187651,281815159173344405303593612030386639300,4753999269073712500858944393672,36348613619248819020208301852234185,41378651200962255605622576806564298,2373973971095984761285114265297955621310923,365496944137257788479896418714723638114491172230326417428350589286639476150732,1229744545258515048831967566889637670120748450230099164884317429203384029237256868796839790794995716592077,10074067360963627159116445991021772807901029450447791467199297601934118569177787195135653262000952294151295439,36348613544294532688325962169225681,19983776343620637429534239497645663155725275605,2700651025271695116664775025046064295481815,34401432955729326045929113350574553,36348613611995264138558121526694362,766340951511002621066085786038799178447356184230629857,1393962083104553252440520084230820749644261,297767842768954025997386648549674226150,334986226591506925170187438473491517927,107672989922924603427946649144337168615704443799778809363173866,36348613619257083251634114519372270,165507141793171028475912715035178439152,6686488073847289242246995027148763607465796259961073154764299823747583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 435350260553162186997526154176307447726385279712837884516659304094136797460262248451042611946158174133730302044469978556511586565363845737434149124900919928698845798284535522141292531040769992300433535032098755308174523304821702733701713019818338367642920209564108893299082245574460142619719620862744885612834585538329447623335118174290517780930206947933584550063835948971034860547864895586286882255236560612336888930153688693056763114433287588688633563796105622485052374389573727328349696603258547187281288379686623855408329031648550795643203527326065033425743635137726471821855389630986509142645498835782363967734824764284194765410218125951638717434852162224465927849326677245415066552056643887080102092391087605342368836145885215006300480518638564546901488794109787691781420766307489984132362684388339876628144505952627283191741303574178909014613368676671045964408774831850320858680910284163830390721732129566037353721242735532897172675311910609284141001852112092455782864310226183639705724814800515461340177918280891657689930651239613715456300748503983369855638502130464248034833401284493952328420654725975903695859317817504183023769996838874891638675746996575521287046019114319999438244942851266671328658553077651685005935709280489543170048151931670334159962617378899916398867848970358905755792282262458866916426026444666464743711205011655825849571458808697721762357013874399836880298416496571022248199341235676453356035101722510835916782707217317103155409225004125383909413498685483066713088093516038825949426888455462409388617940892253132746211911923444063432049520138149635931642824746336181944329919634734263680137872788813045049559766341680790767171443442362187388549809508723707890969002053383322636648926153398139091995296010583153602570749428890715427299543196844887590298055456738237964966268730245546967064470882080652064971528573388074796520845150755108712410203329633257204785116103806099541774931153861374821258569075533890323132661315537545019683812420319024282601578624469277769273826302138714524559272777717851187328262967459659754920753523021056715861095496591304328254442649529557892564295542756725034324506897571605085646377030295512715026592156791519092350301494582620474177722768233036015040115290066326519517373176742014170969189261158977409277863158265017797146556737714633171825618515186738592891705577519857193012103460173299528953210689541930067958616941289402184830662610006627971997575119221721249194292205390977901385654657341255020976907709298096594789353337241822727773003814768523212043510930561917920835601526192289824289388635602648390292308400422752809421294506221516357513469949183023599369487140242401498820827199628526554139426041983650374183229516162466892373445416780239721062666814775682807022998840344312115261898503477511052088164829815427895880322230903509645259125310090304213279996110437467300679216559779494442250365071165304591741057383641873695780875786030289330669051461068671005152404695189098988488585651699465820246621455963451997831498247307236805230220574199098971804429146219959427795779984957954912362752005092802563215408672964002027840113614531190299482834040859333549050550696010235843292261320597735822965895773216419027726965200256447373684785504082804893337957684663015836797444643102806396740969159114720450269328803926987417810547468390471103791009084283750793064514543459952668898232777417979438624186065044397915026057948471054459732963167340294836284240013514430232007518098439824430223348698989631096147071243058133148034853467620034088600503212029996442779162082265008565755389352028529307056239707522892045648432989687819814779959177176536159201652372450721531741143000291169163885434625644971336432830902274739507310153085586967771988458385929357858907045903186126325767187266968440193608231083819524959627408295212189945232271545826386093098972935768405813576387596913027167076584936302729384711987715350307012200088205001822402177946612245358074119241236960966474238919622)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3248480404210543035688134414880,22068687851214777970012093631697441,334986226650931673833344533357150343748,348928272010818129802198241841128772272,3437802975896099713727006167014398001969561378203021808504359744541361,3049094187148236516265884678856758157972146,4009548080819881708530046045771911424463709897593588641394695049023577311816192696,41378651200962255605637963526410937,41378651200962698327495732555649722,137187070651,289791500574969112473386972039515607740,289791500535351403996074101564446773950,180786690877151461277913056608269046465,362234832558000212017263669949102101187,312388539099351519781270118753117082308,25962128096455789640779783964758726,269415772397458143863466829732639541073837354066744008,41378651200962255659665772335010510,993845963730354090201080174089524756296421469681980111,139265988682941478660419882834222964971549876497736866510649786904877040425161396427264724,180786690857339584946068513695331816149,1851276984359812158903595012172658842047191,122151211736,372203474579310141894088338353777873627,4437078158896686718790319641310,30830530399283615249872344632398559,2700651024622568841397317967286723029668576,281816538377193826839723596556755276515,329669314667782341886993695853505942248,3535131607289157078119865295000644822293460630016241767869691069518819791172014829,26611551472501694331934220267066094,3288119872614595078127415235316,36348613611995264102518327780741877,354245183993957794326849152608494523127,180789044280397931634582743388680098553,4437085413632196022885269639932,8511596062154946510101258727719295131371228825481438289056183036500794930574078979209753582113536,281816538684202956582497904731738084097,4157629879028968944717987246691004675172501163125344223665319999326309431081440007,55769548285043651943575206081537208839040279897913017713696095666055680780,34401432955729326045929121403638545,25962752021862366931282220647486235,22068687851210498055109441380160287,2700651025271695116663889076865795320353568,334986226591490000208748882253810766626,2700651024622568841394661654154507363717925,22124778550444591446594294754788921208657580838,180786690877146625427060645504041390887,14553057734112621678889148844889442403919730539839131430094768047432470784308564275226955434169133,329669314529122176121204561909292471086,2700651024622628290324645054591385770300208,334986226591490001536878406972133348148,40891873363221060489669272447750967,149842695593494976071735656122693380108645280220148743877415320657779242917491034586148871266297451325,334985658654310538347041256861419180862,40242836246230291289558373325345602,329669314529127012267511116365095768901,2700651024622628283070057119235482987172679,2700650360657697179471860376453654129316681,5051103672675887553964964516684,329669233399483760924209034749625668430,281815889647099267244372945263656178511,40242766921589419978316412020593491,29208918073457376189238369511019349,10544838510016188251533900306310942291436749129148376814422,334986226650931677965757481639330190167,334986145461851586929980538401551291224,334986145461851586930250752176412169049,334986145461851586929980536201991164762,351586728002387962581041538487933834076,334986226591506929155026502343768937309,42269383506330724808859309045879648,343610791803286033674377261040223228770,36835133924361464071286379633546086,36835133924360283479665662222242663,139265988682941478660419882834222964971549876542338356907711033187948477006491317189055337,139265988682941478660419882834222964971549876542338356907711033187948476970458119439225706,139265988682941478660419882834222964971549876051607620353592184507120765492505627821445995,139265988682941478660419882834222964971549876542338354913869039510574667650776326037672812,5199430377267353556949168984941,5199432795414176724581936763758,5159845313771883211573554451311,5397655544949697129464526443376,5229172374118651645804191093617,5120204632899912386988392813426,5476883707463961467058070393715,5278658539781617894542712935285,40891863459698680045194426265113462,5051103673118555368540612793207,24502874146737336648951355551454072,34401432943640363051731204000977785,40242766921589124632237455900676986,281816538684205374286563181407927276412,40242826342711010330503845198173053,35374988619123491063346348387079038,1140866979290656593186159680177954529046936587538709684353907206509050269922890976656766374783,265862476172011286936547585587996529536,163707095806951563424863613256323665909027014185857,2253088622369300855673414682828819661074941419457855764130782252791890069852490246049016058754,1676260544721728072397509576487847205041532556463739779,48552154674371923907463,5891168000455995861994328345087349777078063075891609299277508800418696,5729408320453092023226326254565231993036240209356365864390887138923401,26773830569670458164952863059579788,1604372926958157698836743419768482128931013011853153165,150108592576136267743495415052044526381317234129262337343469379533459419377191286896971741816943809422,38944762012252738467190892680221583,26611363294734209913816903898600338,135576195987,137186808724,42269383506331905562609613042520982,135891462865046690235074150575779987506521632828456456506701870591794724882395343396018906166293959575,329669314529129429675545782333893776281,388070205934956382462776220,18057492946359418080744302682028840150551647663850601599897999990620347874418546298238118799872928,29207858387111308239065901912298401,43242770778445114142980012639425442,329669314529127011234061102679575761828,36835133924360283479665671080612773,37159692092101738279995128829875110,4714380351523042100796253967271,36672854840489556052283616873845672,32291636424575941931260861657224105,329668746621658110020739245842059760554,346270140607149570930146650425288463275,2700651025758552178941706838402279394415532,12176773166748799625150492976980727700895404975,281815159004974887521045105129060307889,26936278024267008336379222115619762,9809162813379557668365207738423880430771185112591521813427,2700650360008570969491268022784478535914421,32845135911364232669690531008819838737103871325170241798192553391671353412911912719286,329668097535028352202810854116779627448,1287202231928277182200142455520274339261030427176407995,850780496270947030184113091622970377538553910440664842034571482046,359576863403677153798818078271645520831,147926982216576352917457321237696085440610702053306707563651319720749473378802595175639708353778947008,329669314667782341887047864394165261249,265863855068840694855697824928510776258,334986226650931673685770582966497186755,26611551472501989533882590584607684,329669314667782341738987399898625217477,40891873363220765341770689896256455,1481023850745019897055898432343699773166536,301056916409315745814025163,73348740552325189604300,4009416005026383628550044952709339258729360405680012217251936699096541013334037454,147921341859513336332200564367557187664602018873476287201916816464306235874747303888049741159032165328,1220808805828762808090381091907990173921708788377011579296981002864657288219628567976074430882415774012370,1643333277851200350167818181110087466559919368892453844,40288013329350044783573,13069553010992042246355860416995210182237063697913593566169,2285681197990689688334277942275604936221442344173049763329412069889688821978484874374771119073,150108592576139749552585195952003780337302842910703818796862357561807662964202527845520329566303032292,2297891170954439507351533884391,281815158995071367797147947480680502248,18724300373939729926834404903121740827984917192967975396792988424946972944660491895398133482656750,2057533666328840053734244083593872862108137884432016745241150040858557764751419428808701514735,85175122058659227459670459889001581507909737537650231534359536,334986226591490000060922708293792306161,139265988682941478660419882834222964971549876408533885716527294338734167370596747422307316,18824324433768419273541641257096181,42269215117471162128203851665413110,2341268975356205878203607750531360696505335,2204283806928639896099577015850683055830118133167663413892596178876164853846209895615813653496,2204283806928639896099577015850683055805598204513809192158862626441759906908310069660876018682,850780496270947030184693009000118460968403774504092543313112044541,3248480404210434936088977511423]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1917945888078102111374956252806792328240996420846743011917366263752518279983449222102212090206624762932021453433328387476366898346270342284826207009295750119467058626111354952053367521501940287450597219781515653714139477304709750161948821669208505471282019249027865218174850966386204569079679943977430890991880748103796532341465534426511095258881464827646795915557550148694079230346340569156281455779396921731234675905776790963001061352941946559254677056007164682662896856801153119819722916147443228734392068785328299758534199568098171630156348754915389654359313825442643831158234140883938737331132472843702715245577681405870091301526725483368945398920077964627787480379235040903683958165778948636591518410131192354528548739503156842131581453410403363702666941168928210434493502249272860536069351040807332002580476049461985792635725575370171174524664061105350122463909361746193208258563530848064122384189090747479555122217435514296219231407948099808148922644985506006502078687412977360737093467060861296127377200759231404596128256931285154669105999988010212958731383338515191545752447691987467167110314266249384973643388524135164897134231382717701518266957671250073641529375113841241106741132702544136404982192532425002895565375900188574338821383168599992704672824098222105898256812139096143163062975101757951030624319064306123085120380391016329663131768857901199759607803414795032162488590191260602598044442580264718750683342284191346375677519172694834426722489213274058181067981590699019758642910095869601965401541866871278813480558672941718209947579077225550121490782790360958460460652508241645174936359744726248328190558086810321558335979882291688289497141940552529996724106687359951520446421621121353599149069715516404628146110119580702405163714456827150556782036692878041575378379758432852084893348061663684375869204615092866278853312298916078537272746163457449939577310404219141042918716431924408926002311420867518816709280433350018966270473119946113852962441020564358555592617802687156240112011433732388112567994556797101150805176292213679376856832650360747501377647641180185077513913004615235386913014011888182454845558694904252597929281428371805473963234486347529914651306148723568983023301647598514487450799241848372399516520478082769550935466639610119376573555032305164877873267882788680751351216212639838577305311539633883116890029174146848076416212755871963144280993175565399072534367730102590743274066200520168970845687855012260522033408447865211363718650283186526521181579421038226294261177030718049857082366865631950355534289156388033362716592419465664312981667759162645784194714726105217717874876811817017629886281222721680636743700571599541978429784072556354013038418509959923346176531658638692084135876166504129054862977600146695226357977354417879100315172509100939054418191797992372801170695249100644660394740781717698418633799267912514893423916588077730007769630895418159822093646445581845111352497615245178379958338804359651927040576593883288297834510766270842345764251151102519023446754961660224149985730981854264734180849206220635597525356909252942584531157158852066939656434359011510641621010422785544169913738361616393606522903168712925970787590199622791331768279085193469654381403924097565049680414501639129795720146971476057704483656467344906641229897778903493070896658043205375331176659936753996659232351453275754725380879178363996380956667198870313731569887679065697062901023266733357720192273986329517104623470787635794242826787749736345277066052521315791099352261999886352538307190196181450061414060629974838251843794994393960059958371114880048941127990166390155556561955189676441399539669780719634783188357815864334415493469981424324487312626221733449804705302458296627174706924)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [42593921858566266148573758634562561,47371563053654512604162,495763044529238509536813499408909156946471761222818509146648879191514489820164,41378651200961074779814674208363526,2236934569368651618517004326588266284420713452182107461851981407916726507365673923364747744263,3683345481512921768769323933104010867540323146417629805264985555344183580222034952,127620492198068284896796341233463497739,335650840510161551546911232611184972812,388068877769407265973048334,338973910638288843731310175021873173524,319035490701483669729178021451203646485,47375869029320257704982,115709613082,2703769857682865580741826778147,40242836246231619833434049112183847,3248457433439234608620227499048,40891863459697646595110361531946025,1486422505706640579242003248976725815694378,251163777628032233121855967235580183362809800345705169096820004015095421729568974232097835,150108592576139749674068705196628627563502585321492100129856987087140525799729928354724508590723568684,18057492946359418080746114583788146652263274690793248202936087964419427092983103990747340731585581,269077613150468737316842897442509295059623588790051461600412980498251193096234093876876334,6484286827133309937477002677001781651898080253187501893861788225901616,9927283449540262582376835384295729388274069565512793814701729125524771183409264358184604479284936854341948465,41378651200962255659681159054857266,220665883629064880959728941110247461940,350926333013140101358080030046031254581,2253172670360667573028951762454537958628257974707194418348217280880147441795595002901494502454,2700650360008570969486398046258649544168509,140913745681813451726148126357649232962,1069699889406013868998261838917,1486409877147907927196495103754901710279751,449627133973745333101724112925177939858017172735037054915085503118783863329866,285804709538522292373912157109630735435,169496529740660502482443517802074084428,40891863459698680045194425459807310,47375580640600470590543,3288099321908715335158465958993,1039013191181001509108974886385586528624723298582229228067202494315372281649224730287452296320,13732668690003615864693781575792508071997690160757914473602,107065778460608850265677198616495065101089477778196250826478727,2177964680067388825655868675977414116381836,36348613611995264138558119378982031,3248480403915251002112605721744,3248459852176353591022632309906,40891863459697646811283146866955412,30830530399282434243902862874023062,14987908427791193491983169240438849715256562883,38133366592903086007874649097704645,27098388731364037204315770187912390,17000242759148129719289536478786983028753647038859662465071904236392736890974199977162,22068687851214777970012095779476684,3248480404210452950499029423310,334986226650931677818183599426451018959,26936753373896624423361109497648337,16514575536091697451559671002081160173871991138446216384530887271910569644657326789842,329669233478722805394613746869342835923,22068687848796336359231651895088340,4536115777825301100790985168086,334986226591490001536878400371842356439,6471137617292096751133777456745589411463418167251852678410321908864221,116933601584033242607243033996187017525720796599519,2700651025758472938690081951870983779816672,1252389994361261591570544992900283451413731,112498021908509621475820009055347863115289884623480265897678054,121319354978374359577964099074269142554329829446888,273045939277174086615059884103663089286721055667247031229413619276163630165203985716483305,36348603708481443163462066356262123,329669233399475295786528078589718861037,61846441990025262051561823238542164794096663125356203369710350406073619695,281816538773337057115110561200664220912,2700651024622568861949056900735418999674097,18024167037786585969890580297939022790351432682645886801178751373132336519105290022563464562873586,44285042363984153359895118426284024492612446074646080555486637998893962484,362783067045758184324260852053390424903887049774562724148970875505983725245688,252563705030939839641123597313348867321,281815158995071367797147947480680502522,1508709613137665801482099936108461378678161753276814588,3268310416200443119517873313022,896899620176666431362707861996946441581986797663126349316273739007,80356661767205336419247791762621884832238187176470805066388738,43242859934308968200162970861475076,30830500654868174100515509490849032,9345982294349058811381020100017803501952504525117109734276208496558754949947048950365185864996105,5051103673118609405130481046795,40891804034951787901651199498917134,61846441990023855784586727166071709855073209966444666360722721772666262802,26936278010965872715395334322427155,34401432941222511394496344577283349,163707095676267180627118872789222260248279487091990,22123733203013410254319563146368901555558978839,225985959915699186073219292574438266136,2700646372324514261084425772231997808612633,148112887547411795972980754703655199046873712032893758155765421377,303082807343626236128874308040336610626,319035490404374433523173837592878126404,334986226650931677965757479436548838725,2700651025758472938690081447459029421299014,28162481978540848854851634521029403977587916002097460349742378547090134343,112497825749082582939114511650876170894565322913915353217635657,1400961865891750084465633453931906459156453945992713548,9247959864052894011683082671542813360475323105195557075221943994278313517393737469253532055262963864429663568,289791906470754029510015992413751481681,329668746621658108987397322946716898642,28162482003231853884637292543817294542094318711578460083128575792271955283,21696115886713367581569410883856090192613504910596813965333848,1829385139413307597090694040242008062121029684156470531988168433113287745311588465889178129903,54839703463099742184117926415514785609537552906651333455615479,36429733349314492500870156397057535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1591741932695972534748407402805728806975239055171656903514025214667942272566642537693038479537796540933224464139582715125520847184586574310423788615852705743017192400772658242776430069593284606086773478849518405292279973028087088977288829839912914254014051995480139268922390943227578766075195541175966663955616703816446855580143607079478234984938678247038739656234767140147682034912505354727800542615962848589833881634691202254281134894684325659704783811867211076498863293319008461047785262491323879733407670222912144245814756303228957894460245972305023502485952588247000552802967030282211886076797172683831850217716275454056587646826229833275563678420327224884959634774126554193161731168509874271451524772230075263757279358551104302662363979497625342826711018605441528257711852520893778816858237955545184108330216626610512557143811664376614634351229987791652934864774211328473665886312944261131970347821120538319803480871058229542245017112581929620468027261406404599677486836381318534363743155694892434754683041127116954211305702725643066958317544460200386830030454668799856283839766505999952874378535596842897181349851246081707545446469670513111927619309833949088143638464368112003386442067376772376438080714398711248435527040793522380762143407764383349516323575331420260156130653659046840228659337586736022253534368865989024964411483953562180429102322359666845175187517951881863732121201550346034163800009621730970716395717709068503425500770187207522510258060254001594391421097595248835449786480280865254648403679279687120363586302958851272414920979450078369538670686636897234825531744988979243196982092655298622609888266803576744871390767020330661409544234501651223761566987837376869254368025391053890394604267383420107876777936013555258941138834031244817349164668018947405656152548395100589649843407192735245250756049974679255825733180327038377879550394836167919103251359530597303538989302472228337919532228039935848874883503969569174553078066617029108524915417829151314365995286792625297671019062135930922087000410792393693841459604191654082524794922087465761879498597092833141639840419440157790096140538333614433869632579094284811922910576863804680839802529882071551028574551212687573026645951245534310354425738280428027777173896265903526759246648556420130247293324809885557949827747712069152665113425060266393138214711352007194586575055955141124756284259061159544865248708988458263328436070277177394052977394196073901897312173223448281052214362658925587831286295677207565647025179090360488704293460295440953477664703948226176382322923901439978451166826286794249867769092368711068698147862854439114675058000823760962853200835195835678316230338266172844934661967662087253112987840714053698631345804262678616669800348082931567602757295500758170555991883049075898866071319413505956593940386162907455545247103086683329416667436785031119035171841857969570004725083709020103549355641902420601312981595692309581020756236681190898513462512060688215807737524218139542222481122908414669779914153998632486774975994532597067530533568034899271808436060208271896633688829961747962404499426557307435755758343575925492431449336939818126741734067725835510133457853798983217865388386801095029356159712210133206278919969845224048571226476494542438675106826365811527145283203926529262759204633474096556063476458909714019378420538046384720626)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [44285042363984153359895123541673635852525193441617135502404579456340727300,135287402791663185523176824849048864144359351406167740833901786705052576300581674348025349,16514575536091697451559671002081160173871991138447545937035322325895917192672018798086,16514575536091697451559671002081160173871991138447545937035322325896007284458459862535,16514575536091697451559671002081160173871991138447545937035322325895917208067865941512,24285251104995939436711439883986840719821065194149619334830367418872791180778156430857,3763492480380742175149576853002,16514575536091697451559671002081160173871991138446216384699247117253381377437038908939,329669233478722801114410671000509650444,1108274403669304815805864549163408295070591806719326132913317684408894360368729316232402146830,1629755613610933276507333556209174027910957056492175146026696132092455801985696397468536772111,135287402791663185523176824849048864144359351406162296316274490132154698355979495105730066,1108274403669304815805864549163408295070591806719281531439536135418726840272849048495221478933,2700650360008501615829978394264931558397462,60129993189806437965989549655133842637276474333794063032338231521283296212487830011808062761370233629110991689239,1676260545033900396875156731832351840745925584327808536,13731926387110321368124134350590634615138937980970755167770,1128901076985772312471067370379789364547236952361777396640991167279501389019403029671706741268454806132251,2015939396495568536567342651621235372787108293267360398502305575184395708575880732,1676351158135453029134208657396451941024630504339281438,149024512430268897471940703549092979545950187432480099547478716042322763594427917477478823496393168416,218668147472155055475162881373266613796,2015939396495568553024397191654704699614446240653087840648472201244671752854935077,1486422505625510940827396693403717146351145,25962752094399687247799226938988076,346271357670597051563718682635584575023,5199550065941045826481528477238,2971918885238945474910880179000016788884748724690085476426811822216233970467870270,334986226650931675751265480666391516735,42269215117471162128214846781691456,2057533168641227246672212025173752774378363126941638650104928050021383264188501880891050825302,70000534789118536344282701037836252082634972080095475256930079669034003348812244185445770241167693405,573444380992459049732363886901954577087912221572607230741659459461729091529230145365082914584055056012895,70000534789118536344282701037284085419882376967446647742535509141925463090143659418857918186116978272,573444380992459049732363886901050061926531961430624726303662544640639899908418210343570222364781719950945,69726994941178792305626765932599743899598113990064189207679002124831594934219390826309738645539624546,70000534789118536344282701037836252085926784663760016836377789015194874940078977018209821364282562147,9101173711791161894740791744861200448247209201091188842818040136254546037408011793029266427398975218635609700,573444380992459049732363886903764380729792817039806081341557250532051153822897130499286142260531043604069,1039013191181075617859976392764717220472066712849396680914566255193454903521989404905596622438,9318686389029642881836388223280478967820598665241574381160,38332784139955845392633449314084647139803464472301433541888921420781725215740627905854976754465303581104935278210,159656241390585834287429447768323804300118599281239068239860769589299929491355521479972828,281815159004974888111431009471082797022,14152254609978688396832861338927011495967055845905450469630155912975944315538781763756652192077800,40891804028902878600436230202857453,3683412424477403311860960273690040380380456861757105386194313853105254155609708528,397740284326324299370698740,343611360027678466310583013600007395318,363533933075412621109446029187469399811834572899384498446955774443547188087049031275041428911899807577246918474597855817837418495]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1466058120780452823494651649961876133054942712457728694853912609700082419173387472840110153861492138189720210443884797532557596851921657779625738966782264986117568302535430786623640097011082742851749411087943861546842855722805525638737672993386252230271184023921128857858501812279496840114066745856530358927312537078090326921473607520870897248036822411816095424841071889372576420946749651725834056664915226193934961734313277407238511662891476977616807295153415085678039401433605607353210369675712704026628799029483200122290766230868272633840442052461941540557070340463570490572599956007222718186323671439661344186399000811225648355268391922564178436611411412436643809030300952666044376728962263815135253119870914132177587655203336414221633158187289019466268930807126330583549062067883776407295491419674266147815644753772391505945118131467322169641183534119208563019714899862416227775040881809570828768628368471399257617143745938619566030798654547160236917415073097816162279000975624140266766916531576817379058187379297420604000296992394312474270007769852395570333286837993658552204348706792538741746540687073172598137912862550473297646906760315714345926908328188880082068422998548530318110953459218115045910993370657663818610445726705464030374995760370258864895471897977251482582853269295237743713919683389094306410734164907703421392693754134876069160458920279544608621489718258870880670378957786096874950969943465305431013250582991258137457042837803171862186939045141435294246018764397731885084851214908436006692295756615011552761177936322223424884951532277258777203190417182078287998461408432268022451700207275381132020855686051563656696361204202546710658822339835070456454240585671871292012627270171776719766302088641900215619217132668110940817979598897544045594081705127230091809252481353595587979273220174168257829883199803390482050645136031311471743303226536606764811111775972440853028621658623514570703781099321511985030273955700016236606147138850908573255010327822807098310207304992484201285100794318864501523601681055724153856373551373843472949292967090703988862818440183247155771737051168499169966574103859434526911649523248037705972435999100093997147721881339006714252780183263262547554761698330365212839989967032068594428989401041163418195617111055008781404434474359425831863147461107414592705961699094772802460359356524746872080549554416113869998909950347872131926772280169857199553752401008620268099195995701005805848490591315323982990578923586600960302703251753206274341180808790458145482817398420273081170670960139621336099387587577762923316269887619764613547346492809926901047361015059622890929114674685432790383088832927041980640685766211063337700802021441825289910290898895644127715938875686550487001276347905843282163153911682204256072258432844351968033375818989327283286132879448886570114749456074146215842852228686967090564828091777462783263084241279208003946857418354863936365495918476857905352055928446512952885475311012471884528170029291153044764895805174312958961267598372670130706971828172773309)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [329669314608361218967845431165408778394,204621336309722945621448038459299403909772506568859,1287211732179710479923571814734013226645302157484759196,1340496505093030931862917167132658655403395059610565427031117671883131256467956385702899456317,42269383506332938724436915761617214,319035490701483669729160002654647654719,1039013191181001509108974872885865935084393090083832729905202855513001741499519708128899865064,1604378042972228042581206238733214829042679740347587050,27098388731364037204315770993220075,4679299420635788317189412674999996993322800719507953783435164844405025048779726263454459829683292843163097580,4679299420636255609190197232915362811888437339008187976664469210344971816435710429265105964744403588042824190,6471137617292096751133777456745589411463160673301549999291447904606719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 988859332353401860801056443050227048355175928331927932999864153298828760266990554851614182910799869260897585758206402108443420268849844297110095939693714979511974692590452315825020592455409447062155474666259426421929285447023914150262361802792537143652980062073126373068875716551558030725835748862530399718146474204663374885401141585418424168909419151065661615114330314401344785941082399385356535762042167122461598123437019457665142436480408018760976648238577494761701528785274262256819513604909298558041542584938498502978401962832325034700322785553273887784408130290390153351805951590148541524943944379837637435552557801215394279704148005310519700651715317225816142358612800897118146408322347997442459486724788247542675431502278080881771179550874494487882819498975401983972808503061188178406725896626950088668812793229846150054672395072214898193917290747686293854205989352936245944351009451376300601488710060508127845589367601721956385167890948702233807640458337155613413129320341915368902695036238398867551098844801272341018829314351808470668547666765809590115840281308378126683632998263119354734498899418040592981001613952624886932749163186263900280027157095673345666908835486088098521037857453416787955077617946510869457814584352316472602820063764074352202185309927855665243495311972687451310835247148408048463757944062864677632264659166291554308540106498469260236668600985378905413647416805344908561324578458113696244978497868250446885253962668617884912552797221465168742736334205146068650927437299867445545965896373949003706667123060879036834727677213848402670425089071046877892182149952396339272361137244516665662635432946040254105884953514842603369371482980874948050462072348477354293885981284130592874437959816396502841913841900505956278638063399013612275984802951135846515045822336953951520688846463690951050737758376606448766585534400963037157561232958278330173084349212512346446171867889359940780009021028612228351597090657878429823167941851243495873377861982372465644277676716139625735177698564052922814129149501397886955116243642313384794469730473922754153937730918315643907940603847112802137242497109924896574339795594160724794364027458834299872699663688291134592893970300807004434363991335136980710737012744621400000931725961951114465285905851391906758810478385810702154328214562493796208706992034109167419353557217097408122791907288624360762693037441850524658268322023953119133274596871210530537387385067626614647387972914170416318365963403810868312554772263097150188940923179386413415069169474062794035047766117296767382070239392346198934012198390678201171631790386478918832908074569216367290708963868703839229975059210099027179075038101888541028341527157079380975257229295700062013908371737925022686826611261082128280610837888172306910139067441395725901054634404375214981024446569616848407698102152382021898065)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69726994941178792305626765931826613487630265293301897120264320569035955512287868845036299382197164548,4679299420635788317189412674999996993322800719507953783435154977752397156474101971294629887640802257329560070,4714342874379803979978128136712,38332820853848377894415668633599975369300383494209157393900870405366099004074710762476064835920662921620851104267,9486481479277493851650918383696360297705066769897216288543246927377231292820223534773030714292270353241709069,4679299420635788317189412674999996993322800719507953783435164844405035943132866811407989055082149155134609934,38332820853848377894415668633599975369300383494209157393900855435204694035501140729998812471160456638345613777423,4679299420635788317189412674999996993322800719507953783435154977752397151821154919223500726395014382849464849,4679299420635788317189412674999996993322800724444869263493581844849445768347679643021793016738859725128571410,4679299420635788317189412674999996993322800719507953783435163016903524852484996650792926338733050698647312915,38332820853848377894415668633599975369300383494209157393900870405366054413476008141852510657101852308014289230357,4679299420635788317189412674999996993322800719507953783435163016992760501715896345094751342937214997078579734,78915710080621432245403737464796724116816256444039055609548411806498769924091774657331141431282601750878956395033,11585384217219849898347119763769813718651358573351355807760393267446650161782417892975604305619506227660277217754817687184594200225225242,314022468434725911711053157446450998225320502381219196473615717189760509282535365771737106212545959366217569721752109,2308641085631177171886985717294269946141243,51259272625876772153777213957005491282440218748094680812099353325735476444342145627102622027336601186501134490187,122780945911246848835468177378484594197501003045454,1633829685685196928285573346263609110594806508298460247122721896590162163633876871393308678859,330047522103732358644603597,32846388340315753725953159401030014109997935596633653937440150208252200270561843354321,9112358713291313071725374544666616571873170070113118733249077291069774119868972602685814875462427,1112348475621973787978401440540223234792216031123958841531202050254777053712911502146694912814,16575283938973972907095859491943104296416827890682586529004646022879013207314210003821,5009572180864874260986596421099624556931262661906125922284201923803843860642140153078990671605596357333719985,314022468434725911711053157446450998225308741584561417370835807725195026617177190834279011597804915644987178213284787,1686069000720508357427728905896539002091137797684515969764870141699640714340654890804541532267360661752600891540338567064364403033159593141312466,18392238372047398235122429662879215957450854021668573519638361341604164543696856826560469475258865285452431418034101104811181695181614324995983834519211333219681353236383104508619628059647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 128443941702233479626378560004690743753265157402431310612383026280660368928042500986061597832328757643287233028061954420839428775521389529884091909956124433223353230546843111070162428428193516825373829309223363722664978469579896690340153202553131285212904753546612659304182919945329216443756752084037066817319585679265848060310963069928429451519901733039676668716991414042689857962981060830480871395018536382186175745508915671732386698188945517597105762595709141965146557410475536337965648032413997239247876866016152133412404172590430539960861262620268403991033844571988065142015645568855771116212454418036152537987183738015111320753482049282745961488805279330464780225007333060587145147351036077960634200805286220392367980566835317515126284999302190579256378892668177492243274550489621665472693503028269097574188683659624641779363322837044743053763106746017329455154998317569965352123156897695786708856174413950836241549653637101603354056753600374942856100975546844698079704090308758189613204203429504639502832026907580684911499311919495187639569874072043719289748910362851113558596299953183042523618328760748979346659081927252408659973557914479962858868891273723868848667131494757587384879030678623465531423729253691579151763469210447553474732818946064390076758305337235530285613610982166849847852895622234724705296297576087541561829489670486208013613954518814036510945237838568545469910285560180316216338206932727161632479482002853425529347406107162572567386680785553985797291298118115880064729564552355593963140142539241533978970598805928563800951592966208969433835767545750532334559278447930544575216411637075810327264867017144573423127162267647096766967951090689168073194566296304479843391366404462283711215808528904192925322581849290752277920046746706425385077323507031024670178964850328096041789765084135971852754836583504811541376930825209532856577059468259797415770802202614745502623641268664480143304827618033316974810872148434320673516863679041273880718291907927719944037629021562452747131827113227925541864093007039222081110150358088769069492509796044073665050611003351989524966253818651700601124754100644795364470829395170079678466565203345321012102918778569194421191979144187700360048811782737897919264763254809592840334723620254040124838164531484923077825244508206279509310962005450184150936814459469801782615451764731716305444342315866146157195980957654768879783329123578456824907317190498406438713138763670505383240968995313718051107501877734520983914431366055332711469014096701639657113100755505933501560122465475536176864124322563769372146279092959233163296409858980650491134748793414698977195858108934966107027497819782579702499992039064651134939420216190744612354819815730793741532870374847717366958901142919891638344804015646194925231691450779060452216069583711401301084615775445366774121212367204293722131590555161032383558183741815665182749158059967643769114001081999895268696663916954318521254236262213215143592782)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1112348475743568490200851250030808301365630599519980566959869941555440550894462674610358951403,38332820853852205816986905987774981242768034908560648790833952635772485209323410327072395394655742410157340073471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11457912366441104686932168021080667200926642094759814099821868053770007274225385888562104755520473880298238110594515186956583195243906652865908484805186745940161183028384972044049184438030163156050493949227121818288165937321929443376380866922521482655624121792882493187535857129577396967081104188925096874745976428135038864054842661885998029220759555723127890470585113681789900975349532793070190242075977758084131954114474961394579704406252436066125987465618747210399546940475228456370954636936690143504364544277055313768220379742761798345060957553848955194201993148093704641357860018489800155929042320513251501523979761347759041871649847731841147926114251975443619895024349699889066778061359613331701839339571547137843890993647389638044219430340291482560393117606995377707717678602173863531946111688895321894261791112441865710759140882538924335657405330848870680849424023209404970846756437692856568333738193746934108189308107071032571670063560152079206075657754577960233735443960691472391755527908173039723027686339066020190371423665708246707101444458075457200593041746150123796394064370326489088273484753637461130562256314660526641432591025590604201790723206686628153049492084577226706693067232610810997981809714039919406094868697552926838375614242806852262804817071654461548175208092938435835776283460629863871425581209818373194628380651319742859391846880720855974634513810441565649600995882687298436470551022235001142221544626717418571568654021268713441514070765107934827570063395180434481525671376566692638507330672273757729967809902397298959810052855702089836863730927034624998301911029826860109347271692993829358876704535848447822388211627703222141353512370969199189580901955126610728995400779117906030826253422597531437448699452177542073997716336844180895646320368561858754169837352309289301420382109420902895987571298993557723795443939899568559716279918051655048480266581714888090300629043077473515892386482140154553276489960399977400407638143030612454853431294374439125209521670930480990243040667260018933535611415188029510300923253572588777633432171386574882609232119038172166143727941667869495399972202438640732871795534419536336120771425253164359973303874186827689287824911715250412430750021456618342318860497964860459694804070415736071105322562212985177167441962447467427797835930791236381777704248501558715632847417617896379845989630285295334463087501586382967797397301779299245654318134316745666787729731956173422685091879177291329148243842065278719416038646357007534709237721800890717846295190048200516958323629128611579360541584850318549598857389175615689175738286036343700888618223547323042009830090566856290474847879032300039826580583511414794658654306078014720455828717579534357723083791668988446074545693291060103770730765342624460869381881696255756997)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4679299420635788317189412674999996993322975969034719414615865307893727971555383457271125002114988440111128070,571203542558079628563160726928710570473996089970058522291975745592496090277746866166102343192540606471689,571203542558079628563160726928710570473996089970058522291975745592494760725410790957459717285519185518093,8511596062154764362641529654157029034200091563959214612660572438545998009114721354840509406879271,8511596062155614295120453721248206601001334978167146251271107505037515762018618903859890959261552,4697656369090224592450005222383697414090743299480934996608970382376754899019247646727505090832416118730235762,69726994941178792609183630680191872025987696247484040304287229831147470666170838770101822941120536436,4697656369090224592446523656171977731266273468479896105770776841384668052458660624281313161722385442036359032,2572472061417531547313204195011313651661754040450882828272793905789847344190054267263061485526879206331926930430709833597,8511596062154764362636101899974029837539611674036932366979950408014786198110428399474793412403071,8511596062154764362620722931838374134387856855722184614920966270523150122341866899004996213383047,69726994941171829658588956829865777909708663200963246246295946441117558939707625516090930071628521352,8511596062155614295120454825662428402845523451525587910907008279985156962336633126588738212831123,69726994941178792305626756884465200625742637421252749471089869135481036567180309531748645240259583984,4679299420636255572522553008970382594067911689618932855327876263653694204227991653583558008477666503481729023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 13689506959918712599126147211202026950155353873395564068416348592361177720634098983481562120103012132479356709707905160455038589406254527061026723258762945923124038882936281494276732773104719761243013356820928344459316933921634229182663859970837032083509334619240894403857179431440317273205213665095481318273891991000480698001552793524467686435535596235191381532298537406316527634570841603642930811012379368722452372689772237511468366422624630903151702225084891129055245532017578953063338782749549165026793211380904002582832673765978384655509198227275832716545838917372061701944235172618070358310850027652620250237052079122818707853292340756948636078964642440866967508004578478939790169139138217767152914311370383900082095538430703005145217068190557527568471077551804672348184213920946550625377872476006859291147002718885249943768280030083941988314223165783246558728047544983740374069262294141840864631668110457552237610788065478641548171153303482063041395872320188231985660457201766213081558881604118330766927215989283362709526413677996095247724012496181995288482827455756354818362147157775921367215755796186291765122716821765476956055416831768895127651782663526189835503556423343169277269397068361780480381979426939818476759067112323580566498624386521407646564966064014174706910086715452503890321280471310566581449839258657732089720083697644900604522118992274492627195846885957496747619880331885533368873913920227006301236495261347901236243239780790335645451325409315153485932620125861828798210453182144902873833743650251361715730949214409522436259699711104904349473284664515508640083651632793254669098015916914902359045622798768917473971854843973024673166686155666051764633087806225651626143602633689865030725322846579369526029385394301463506337271392269980406251374550191309344794672844108288234006016772797919010664562209287995801753155360242955429616423672325619655589675797588743045010020393441231803594501145550442870434292168049686485895167938603391735073531112833651351615420357641690061523474823400959881996626395110709222518793938709175337853309719576600726579228392251731711686828682161020972103584492249185649405388002820331493118655710077817661034983825584186665601208595695177196673137886793795390753144800971165190976895233819510404515308285521585215584488045228406413958375475561124098714788824564001847036837300527383553329237918766809363374378501014071948951341833586742976173010198422807845009914155198173603056800302573937737471704155189486750929068571275711938499790303086474755116683919436338697152708694687787564005388526295623125692735445126009203963965449239437542120019719566594237245050781378990463130452647339626848879542829335347085102265524214265171372630685599678347673823027129373563104035815496567204359496899830984684809464899921838307544134273399855979276240715873182157374415061299995456043283369099213287082083510791379754152729616636999273515189429195425100168239369789579708546620459846477)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126832664939087098279904159287825431528856578379374112537256207948361223680833034223984737]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 98 s8 8192 (Replay.Compact.unpack 98 8192 1361040368081525473408548936656786734913639548981120876203041393034914622474935354309328635511333129343101397552770485917891617364862812154536610083330409711143501205581617909348686794162625172079641199903638082827682692636205003234110974526896975872095270058292233005322281146224068738128667540875604271173692137535278903322310374540222559908310465877442859777080372087999438012521757153830430195910341078218254068489781012488000434330586941860439625743999929034621610435300571655637653943125429482497428820082638428547011974566787148854678621807841917828656530952)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228267037403992838700517349213414247504068071547157183264456712 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))) 8289
  rw [show get s9 8289 = 62419173374090228267037403992838700517349213414247504068071547157183264456712 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228267037403992838700517349213414247504068071547157183264456712)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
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
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228267037403992838700517349213414247504068071547157183264456712 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228267037403992838700517349213414247504068071547157183264456712 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b124 b125 b127
